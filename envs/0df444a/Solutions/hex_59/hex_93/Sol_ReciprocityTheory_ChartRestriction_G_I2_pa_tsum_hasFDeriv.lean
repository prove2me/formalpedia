-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.pa_tsum_hasFDeriv
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:49:32.727595+00:00
-- url     : https://prove2.me/submissions/e3de4c6d-2932-411e-ad65-bde5f959d06b

import Definitions.hex_8f.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAB
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_de.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_RCauchy
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Classical Complex Metric in
theorem aux_cauchy {ι : Type} [Fintype ι] (G : EuclideanSpace ℂ ι → ℂ) (hG : Differentiable ℂ G)
    (R u : ℝ) (hu : ∀ v, ‖v‖ ≤ R + 1 → ‖G v‖ ≤ u) (y : EuclideanSpace ℂ ι) (hy : ‖y‖ ≤ R) (i : ι) :
    ‖fderiv ℂ G y (EuclideanSpace.single i (1:ℂ))‖ ≤ u := by
  set φ : ℂ → ℂ := fun t => G (y + t • EuclideanSpace.single i (1:ℂ)) with hφ
  have hφd : Differentiable ℂ φ := hG.comp ((differentiable_const y).add (differentiable_id.smul_const _))
  have hderiv : deriv φ 0 = fderiv ℂ G y (EuclideanSpace.single i (1:ℂ)) := by
    have h1 : HasDerivAt (fun t : ℂ => y + t • EuclideanSpace.single i (1:ℂ)) (EuclideanSpace.single i (1:ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).smul_const (EuclideanSpace.single i (1:ℂ))).const_add y
    have h2 : HasFDerivAt G (fderiv ℂ G y) (y + (0:ℂ) • EuclideanSpace.single i (1:ℂ)) := by
      simpa using (hG y).hasFDerivAt
    exact (h2.comp_hasDerivAt (0:ℂ) h1).deriv
  have hbd : ‖deriv φ 0‖ ≤ u / 1 := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hφd.diffContOnCl ?_
    intro t ht
    apply hu
    have h1 : ‖t‖ = 1 := by simpa using ht
    calc ‖y + t • EuclideanSpace.single i (1:ℂ)‖ ≤ ‖y‖ + ‖t • EuclideanSpace.single i (1:ℂ)‖ := norm_add_le _ _
      _ ≤ R + 1 := by
        rw [norm_smul, EuclideanSpace.norm_single]
        simp [h1, hy]
  rw [hderiv] at hbd
  simpa using hbd

open Classical in
theorem aux_fderiv_norm {ι : Type} [Fintype ι] (G : EuclideanSpace ℂ ι → ℂ) (hG : Differentiable ℂ G)
    (R u : ℝ) (hu : ∀ v, ‖v‖ ≤ R + 1 → ‖G v‖ ≤ u) (y : EuclideanSpace ℂ ι) (hy : ‖y‖ ≤ R) :
    ‖fderiv ℂ G y‖ ≤ Fintype.card ι * u := by
  have hR : 0 ≤ R := le_trans (norm_nonneg _) hy
  have hu0 : 0 ≤ u := le_trans (norm_nonneg _) (hu 0 (by simpa using by linarith))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1:ℂ) := by
    have := (EuclideanSpace.basisFun ι ℂ).sum_repr v
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using this.symm
  calc ‖fderiv ℂ G y v‖ = ‖fderiv ℂ G y (∑ i, v i • EuclideanSpace.single i (1:ℂ))‖ := by rw [← hv]
    _ = ‖∑ i, v i • fderiv ℂ G y (EuclideanSpace.single i (1:ℂ))‖ := by simp [map_sum, map_smul]
    _ ≤ ∑ i, ‖v i • fderiv ℂ G y (EuclideanSpace.single i (1:ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, ‖v‖ * u := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le v i) (aux_cauchy G hG R u hu y hy i) (norm_nonneg _) (norm_nonneg _)
    _ = Fintype.card ι * u * ‖v‖ := by simp [Finset.sum_const]; ring
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex Metric
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
theorem _root_.solution {κ : Type} (G : κ → EuclideanSpace ℂ ι → ℂ) (hG : ∀ k, Differentiable ℂ (G k))
    (hb : ∀ R : ℝ, ∃ u : κ → ℝ, Summable u ∧ ∀ k v, ‖v‖ ≤ R → ‖G k v‖ ≤ u k)
    (x : EuclideanSpace ℂ ι) :
    Summable (fun k => fderiv ℂ (G k) x) ∧
      HasFDerivAt (fun y => ∑' k, G k y) (∑' k, fderiv ℂ (G k) x) x  := by
  classical
  set R' : ℝ := ‖x‖ + 1 with hR'
  obtain ⟨u, hus, hu⟩ := hb (R' + 1)
  have hR0 : 0 < R' := by positivity
  have hbound : ∀ k y, ‖y‖ ≤ R' → ‖fderiv ℂ (G k) y‖ ≤ Fintype.card ι * u k :=
    fun k y hy => aux_fderiv_norm (G k) (hG k) R' (u k) (fun v hv => hu k v hv) y hy
  have hxs : x ∈ Metric.ball (0 : EuclideanSpace ℂ ι) R' := by
    rw [mem_ball_zero_iff]; simp [hR']
  have hsum : Summable (fun k => (Fintype.card ι : ℝ) * u k) := hus.mul_left _
  refine ⟨?_, ?_⟩
  · exact Summable.of_norm_bounded hsum (fun k => hbound k x (by simp [hR']))
  · exact hasFDerivAt_tsum_of_isPreconnected hsum Metric.isOpen_ball (convex_ball (0 : EuclideanSpace ℂ ι) R').isPreconnected
      (fun k y _ => (hG k y).hasFDerivAt)
      (fun k y hy => hbound k y (le_of_lt (mem_ball_zero_iff.mp hy)))
      (Metric.mem_ball_self hR0)
      (Summable.of_norm_bounded hus (fun k => hu k 0 (by simp; linarith)))
      hxs

