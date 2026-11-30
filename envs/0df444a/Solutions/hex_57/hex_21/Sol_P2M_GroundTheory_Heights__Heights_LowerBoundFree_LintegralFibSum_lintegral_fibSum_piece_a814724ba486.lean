-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_lintegral_fibSum_piece_a814724ba486
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:19:50.214942+00:00
-- url     : https://prove2.me/submissions/0ad33d6d-8a03-4e78-bd6d-40814d9db217

import Mathlib
import Definitions.hex_4f.hex_2b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeG
import Definitions.hex_6e.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LintegralFibSum
import Theorems.hex_23.hex_df.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_measurable_jacN_4767fc39f727
import Theorems.hex_3d.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_Geo_abs_det_restrictScalars


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MeasureTheory Set Filter Function ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.LintegralFibSum
variable {e : ℕ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.LintegralFibSum
theorem _root_.solution {D : Set (Fin e → ℂ)} (hD : MeasurableSet D) {Q : (Fin e → ℂ) → (Fin e → ℂ)}
    (hQd : ∀ u ∈ D, DifferentiableAt ℂ Q u)
    (hdet : ∀ u ∈ D, LinearMap.det (fderiv ℂ Q u : (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) ≠ 0)
    (hinj : InjOn Q D) {h : (Fin e → ℂ) → ℝ} (hm : Measurable fun u : D => h u) :
    Measurable (fun y => ENNReal.ofReal (fibSum D Q h y)) ∧
      ∫⁻ y, ENNReal.ofReal (fibSum D Q h y) = ∫⁻ u in D, ENNReal.ofReal (h u) := by
  have hf' : ∀ u ∈ D, HasFDerivWithinAt Q ((fderiv ℂ Q u).restrictScalars ℝ) D u :=
    fun u hu => ((hQd u hu).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hJpos : ∀ u ∈ D, 0 < jacN Q u := fun u hu => pow_pos (norm_pos_iff.mpr (hdet u hu)) 2
  have hval : ∀ u ∈ D, fibSum D Q h (Q u) = h u / jacN Q u := by
    intro u hu
    have : D ∩ Q ⁻¹' {Q u} = {u} := by
      ext w
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨hw, hq⟩ => hinj hw hu hq, fun hw => by subst hw; exact ⟨hu, rfl⟩⟩
    simp only [fibSum, this, finsum_mem_singleton]
  have hzero : ∀ y, y ∉ Q '' D → fibSum D Q h y = 0 := by
    intro y hy
    have : D ∩ Q ⁻¹' {y} = ∅ := by
      ext w
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      exact fun hw hq => hy ⟨w, hw, hq⟩
    simp [fibSum, this]
  have hE := measurableEmbedding_of_fderivWithin hD hf' hinj
  have hext : (fun y => ENNReal.ofReal (fibSum D Q h y)) =
      extend (D.domRestrict Q) (fun u : D => ENNReal.ofReal (h u / jacN Q u)) 0 := by
    funext y
    by_cases hy : ∃ u : D, D.domRestrict Q u = y
    · obtain ⟨u, rfl⟩ := hy
      rw [hE.injective.extend_apply]
      exact congrArg ENNReal.ofReal (hval u u.2)
    · rw [extend_apply' _ _ _ hy, hzero y fun ⟨u, hu, hq⟩ => hy ⟨⟨u, hu⟩, hq⟩]
      simp
  refine ⟨?_, ?_⟩
  · rw [hext]
    exact hE.measurable_extend (ENNReal.measurable_ofReal.comp
      (hm.div ((measurable_jacN Q).comp measurable_subtype_coe))) measurable_const
  · rw [← setLIntegral_eq_of_support_subset (s := Q '' D) (fun y hy => by
        by_contra h'
        exact hy (show ENNReal.ofReal (fibSum D Q h y) = 0 by rw [hzero y h', ENNReal.ofReal_zero])),
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD hf' hinj]
    refine setLIntegral_congr_fun hD fun u hu => ?_
    have hJ : |((fderiv ℂ Q u).restrictScalars ℝ).det| = jacN Q u := abs_det_restrictScalars _
    rw [hval u hu, hJ, ← ENNReal.ofReal_mul (hJpos u hu).le]
    congr 1
    field_simp [(hJpos u hu).ne']
end GroundTheory.Heights₂.Heights.LowerBoundFree.LintegralFibSum
