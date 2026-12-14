-- Prove2me | solution 1 for AdaptiveRLDC.LowerBound.claim_5_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:50:46.236836+00:00
-- url     : https://prove2.me/submissions/83d6030d-c045-4eac-8231-1ca61d8b900b

import Definitions.hex_2b.hex_77.Def_AdaptiveRLDC_LowerBound_Construction

open scoped BigOperators
noncomputable section

open AdaptiveRLDC.LowerBound

namespace P2M_a2af35fc

/-- A decision tree's output and queried set depend only on the queried coordinates. -/
theorem tree_agree {n : ℕ} (T : DecodeTree n) (y y' : Cube n)
    (h : ∀ i ∈ queriedSet T y, y i = y' i) :
    T.eval y = T.eval y' ∧ queriedSet T y = queriedSet T y' := by
  induction T with
  | leaf a => exact ⟨rfl, rfl⟩
  | node i next ih =>
    have hi : y i = y' i := h i (by simp [queriedSet])
    have h' : ∀ j ∈ queriedSet (next (y i)) y, y j = y' j :=
      fun j hj => h j (by simp [queriedSet, hj])
    obtain ⟨h1, h2⟩ := ih (y i) h'
    refine ⟨?_, ?_⟩
    · show (next (y i)).eval y = (next (y' i)).eval y'
      rw [← hi]; exact h1
    · show insert i (queriedSet (next (y i)) y) = insert i (queriedSet (next (y' i)) y')
      rw [← hi, h2]

theorem overwrite_agree {n : ℕ} (c c' : Cube n) (H : Sets n) (κ : H → Bool) (W : Sets n)
    (hview : ∀ i ∈ W, c i = c' i) (i : Fin n) (hi : i ∈ H ∨ i ∈ W) :
    overwrite c H κ i = overwrite c' H κ i := by
  unfold overwrite
  by_cases hH : i ∈ H
  · simp [hH]
  · simp only [hH, dite_false]
    exact hview i (hi.resolve_left hH)

theorem event_imp {n : ℕ} (c c' : Cube n) (H : Sets n) (κ : H → Bool) (b : Bool)
    (W S : Sets n) (hS : S ⊆ W) (hview : ∀ i ∈ W, c i = c' i) (T : DecodeTree n)
    (hT : T.eval (overwrite c H κ) = some b ∧ queriedSet T (overwrite c H κ) \ H = S) :
    T.eval (overwrite c' H κ) = some b ∧ queriedSet T (overwrite c' H κ) \ H = S := by
  have hag : ∀ i ∈ queriedSet T (overwrite c H κ),
      overwrite c H κ i = overwrite c' H κ i := by
    intro i hi
    apply overwrite_agree c c' H κ W hview
    by_cases hH : i ∈ H
    · exact Or.inl hH
    · right
      apply hS
      rw [← hT.2]
      exact Finset.mem_sdiff.mpr ⟨hi, hH⟩
  obtain ⟨h1, h2⟩ := tree_agree T _ _ hag
  exact ⟨h1 ▸ hT.1, h2 ▸ hT.2⟩

theorem weights_eq {n : ℕ} (τ : PMF (DecodeTree n)) (c c' : Cube n) (H : Sets n)
    (κ : H → Bool) (b : Bool) (W S : Sets n) (hS : S ⊆ W) (hview : ∀ i ∈ W, c i = c' i) :
    guessedWeights τ c H κ b S = guessedWeights τ c' H κ b S := by
  have hview' : ∀ i ∈ W, c' i = c i := fun i hi => (hview i hi).symm
  unfold guessedWeights treeProb
  congr 3
  funext T
  exact decide_eq_decide.mpr
    ⟨event_imp c c' H κ b W S hS hview T, event_imp c' c H κ b W S hS hview' T⟩

theorem htTerm_eq {n : ℕ} (τ : PMF (DecodeTree n)) (c c' : Cube n) (p : ℝ) (H : Sets n)
    (κ : H → Bool) (b : Bool) (W : Sets n) (hview : ∀ i ∈ W, c i = c' i) (S : Sets n) :
    htTerm (guessedWeights τ c H κ b) p (indicator W) S =
      htTerm (guessedWeights τ c' H κ b) p (indicator W) S := by
  unfold htTerm
  by_cases hS : S ⊆ W
  · rw [weights_eq τ c c' H κ b W S hS hview]
  · have hmon : monomial (indicator W) S = 0 := by
      unfold monomial
      obtain ⟨i, hiS, hiW⟩ := Finset.not_subset.mp hS
      apply Finset.prod_eq_zero hiS
      simp [indicator, hiW]
    rw [hmon, mul_zero, mul_zero]

theorem cht_congr {n : ℕ} (μ μ' : Sets n → ℝ) (p Γ : ℝ) (x : Cube n)
    (h : ∀ S, htTerm μ p x S = htTerm μ' p x S) : cht μ p Γ x = cht μ' p Γ x := by
  unfold cht chtValues CHTFeasible
  simp only [h]

end P2M_a2af35fc

theorem solution {n : ℕ} (τ : PMF (DecodeTree n)) (c c' : Cube n)
    (m p r : ℝ) (hm : 0 < m) (hp : 0 < p) (hp1 : p ≤ 1) (hr : 1 < r)
    (H : Sets n) (κ : H → Bool) (b : Bool) (W : Sets n)
    (hview : ∀ i ∈ W, c i = c' i) :
    guessedEstimate τ c m p r H κ b W = guessedEstimate τ c' m p r H κ b W := by
  unfold guessedEstimate
  exact P2M_a2af35fc.cht_congr _ _ _ _ _ (P2M_a2af35fc.htTerm_eq τ c c' p H κ b W hview)

