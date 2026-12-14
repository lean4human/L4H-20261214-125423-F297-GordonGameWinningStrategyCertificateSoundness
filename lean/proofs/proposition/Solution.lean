import Target

theorem gordonCert_sound {n : ℕ} (advance : Fin n → Fin n → Fin n)
    (strategy : ℕ → Fin n → Finset (Fin n) → Finset (Fin n) → Fin n) :
    ∀ (fuel : ℕ) (winnerToMove : Bool) (current : Fin n) (visited used : Finset (Fin n)),
      gordonCertificate advance strategy winnerToMove fuel current visited used →
        ∀ evaluationDepth ≥ fuel,
          (gordonWins advance evaluationDepth current visited used ↔ winnerToMove = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro winnerToMove current visited used hc d _
    simp only [gordonCertificate] at hc
    obtain ⟨hw, hno⟩ := hc
    subst hw
    cases d with
    | zero => simp [gordonWins]
    | succ d =>
      simp only [gordonWins]
      constructor
      · rintro ⟨step, hl, _⟩
        exact absurd hl (hno step)
      · intro h; cases h
  | succ fuel ih =>
    intro winnerToMove current visited used hc d hd
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hd' : d ≥ fuel := by omega
    cases winnerToMove with
    | true =>
      simp only [gordonCertificate] at hc
      obtain ⟨hl, hchild⟩ := hc
      have := ih false _ _ _ hchild d hd'
      simp only [gordonWins]
      constructor
      · intro _; trivial
      · intro _
        refine ⟨_, hl, ?_⟩
        intro hw
        have := this.mp hw
        cases this
    | false =>
      simp only [gordonCertificate] at hc
      simp only [gordonWins]
      constructor
      · rintro ⟨step, hl, hnot⟩
        exact absurd ((ih true _ _ _ (hc step hl) d hd').mpr rfl) hnot
      · intro h; cases h

theorem wishpool_solution : wishpool_target_prop := by
  intro n advance strategy fuel winnerToMove current visited used hc evaluationDepth hd
  exact gordonCert_sound advance strategy fuel winnerToMove current visited used hc evaluationDepth hd
