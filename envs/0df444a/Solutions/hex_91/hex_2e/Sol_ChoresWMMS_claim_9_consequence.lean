-- Prove2me | solution 1 for ChoresWMMS.claim_9_consequence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:18:27.893053+00:00
-- url     : https://prove2.me/submissions/400a9122-0931-4dec-b2f7-34fc236ee491

import Theorems.hex_d3.hex_2e.Thm_ChoresWMMS_claim_9

open ChoresWMMS Finset in
theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : ChoresWMMS.Instance N M) (hI : I.Valid) (α : ℝ) (hα : 0 ≤ α) :
    (∀ (i : N) (S : Finset M), (roundWeights I).cost i S = I.cost i S) ∧
    (∀ (i : N) (S : Finset M), (roundWeights I).cost i S ≤ α * WMMS (roundWeights I) i →
      I.cost i S ≤ 2 * α * WMMS I i) ∧
    (∀ A : M → N, IsApproxWMMS (roundWeights I) α A → IsApproxWMMS I (2 * α) A) := by
  have h0 : ∀ (i : N) (S : Finset M), (roundWeights I).cost i S = I.cost i S :=
    fun _ _ => rfl
  have h1 : ∀ (i : N) (S : Finset M), (roundWeights I).cost i S ≤ α * WMMS (roundWeights I) i →
      I.cost i S ≤ 2 * α * WMMS I i := by
    intro i S h
    rw [h0] at h
    have := claim_9 I hI i
    nlinarith
  exact ⟨h0, h1, fun A hA i => h1 i _ (hA i)⟩
