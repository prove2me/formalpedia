-- Prove2me | solution 1 for DelayedGamesMAO.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T10:56:22.578744+00:00
-- url     : https://prove2.me/submissions/f289b85c-4282-40d0-a199-d1dfeb22fc5c

import Mathlib
import Definitions.hex_5c.hex_46.Def_TimeVaryingGames_DGF
import Definitions.hex_97.hex_77.Def_DelayedGamesMAO_IsGradientOn


theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Set E) (hWne : W.Nonempty) (hWc : IsCompact W) (hWcv : Convex ℝ W)
    (ℓ : E →L[ℝ] ℝ) {k : ℕ} (z : Fin k → E) (hz : ∀ i, z i ∈ W)
    (α : Fin k → ℝ) (hα : ∀ i, 0 ≤ α i)
    (ψ : E → ℝ) (dψ : E → E →L[ℝ] ℝ) (hψc : ConvexOn ℝ W ψ)
    (hψd : DelayedGamesMAO.IsGradientOn W ψ dψ)
    (w : E) (hw : w ∈ W)
    (hmin : ∀ x ∈ W, ℓ w + ∑ i, α i * TimeVaryingGames.bregman ψ dψ w (z i) ≤
      ℓ x + ∑ i, α i * TimeVaryingGames.bregman ψ dψ x (z i)) :
    ∀ u ∈ W, ℓ (w - u) ≤
      ∑ i, α i * (TimeVaryingGames.bregman ψ dψ u (z i) - TimeVaryingGames.bregman ψ dψ w (z i)) -
        (∑ i, α i) * TimeVaryingGames.bregman ψ dψ u w := by
  intro u hu
  set F : E → ℝ := fun x => ℓ x + ∑ i, α i * TimeVaryingGames.bregman ψ dψ x (z i) with hF
  set F' : E →L[ℝ] ℝ := ℓ + ∑ i, α i • (dψ w - dψ (z i)) with hF'
  have hD : HasFDerivWithinAt F F' W w := by
    refine ℓ.hasFDerivWithinAt.add ?_
    refine HasFDerivWithinAt.fun_sum (fun i _ => ?_)
    refine HasFDerivWithinAt.const_smul ?_ (α i)
    unfold TimeVaryingGames.bregman
    simp only [map_sub]
    exact ((hψd w hw).sub_const _).sub ((dψ (z i)).hasFDerivWithinAt.sub_const _)
  have hloc : IsLocalMinOn F W w := IsMinOn.localize (fun x hx => hmin x hx)
  have hseg : segment ℝ w u ⊆ W := hWcv.segment_subset hw hu
  have h0 := hloc.hasFDerivWithinAt_nonneg hD (y := u - w)
    (mem_posTangentConeAt_of_segment_subset (by simpa using hseg))
  simp only [hF', ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    smul_eq_mul] at h0
  unfold TimeVaryingGames.bregman
  have e1 : ∀ i, α i * (ψ u - ψ (z i) - dψ (z i) (u - z i) - (ψ w - ψ (z i) - dψ (z i) (w - z i)))
      = α i * (ψ u - ψ w) - α i * (dψ (z i) (u - w)) := by
    intro i
    have : dψ (z i) (u - z i) - dψ (z i) (w - z i) = dψ (z i) (u - w) := by
      rw [← map_sub]; congr 1; abel
    linear_combination (-(α i)) * this
  simp only [e1, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have e2 : ∑ i, α i * (dψ w (u - w) - dψ (z i) (u - w))
      = (∑ i, α i) * dψ w (u - w) - ∑ i, α i * dψ (z i) (u - w) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have e3 : ℓ (w - u) = - ℓ (u - w) := by rw [← map_neg, neg_sub]
  rw [e3]
  have := h0
  rw [e2] at this
  nlinarith [this]
