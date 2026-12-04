-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PtsBilinear_proof_48e4943e32d8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:59:42.490347+00:00
-- url     : https://prove2.me/submissions/3ceeaba2-77d5-40bd-a187-5df53564b082

import Mathlib
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_d5.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasChainA
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_19.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsBilinear
import Definitions.hex_7d.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PtsIntegrable
import Definitions.hex_3e.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsBilinear
import Theorems.hex_c5.hex_08.Thm_P2M_GroundTheory_Heights__Heights_PointsBilinear_sheetDensity_sum_left_f5fa1d80af90
import Theorems.hex_f6.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_PointsBilinear_sheetDensity_sum_right_576edd36545f
import Theorems.hex_9a.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_PointsBilinear_finsum_mem_sum_comm_99abf742b05d
import Theorems.hex_6c.hex_06.Thm_P2M_GroundTheory_Heights__Heights_PointsBilinear_integrable_fibreSum_ca6e862a0c18
import Theorems.hex_7d.hex_18.Thm_P2M_GroundTheory_Heights__Heights_PtsIntegrable_of_found_b82b619ee420
import Theorems.hex_61.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_fibreFinite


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo
open scoped ContDiff
open PointsBilinear
namespace GroundTheory.Heights₂.Heights
namespace PtsBilinear
theorem _root_.solution (hAbs : Inter.PtsAbsIntegrable.Statement) (hMeas : PtsSumMeasurable.Statement) :
    PtsBilinear.Statement := by
  have hInt := PtsIntegrable.of_found hAbs hMeas
  intro K _ ι _ P n L T _ u v hP hL hu hv
  unfold ptsIntegral
  by_cases hΨ : ∃ Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1 + 1) → ℂ), IsGoodProj P Ψ
  · simp only [dif_pos hΨ]
    have hfin := fibreFinite K ι P (n + 1) hΨ.choose hP hΨ.choose_spec
    unfold ptsIntegralAt
    constructor
    · rw [← integral_finsetSum _ fun t _ =>
        integrable_fibreSum hInt hΨ.choose L hP hΨ.choose_spec hL hv (hu t)]
      congr 1
      funext y
      rw [finsum_mem_congr rfl fun w _ => sheetDensity_sum_left P hΨ.choose _ u y w,
        finsum_mem_sum_comm (hfin y)]
    · rw [← integral_finsetSum _ fun t _ =>
        integrable_fibreSum hInt hΨ.choose L hP hΨ.choose_spec hL (hu t) hv]
      congr 1
      funext y
      rw [finsum_mem_congr rfl fun w _ => sheetDensity_sum_right P hΨ.choose L hu v y w,
        finsum_mem_sum_comm (hfin y)]
  · simp only [dif_neg hΨ, Finset.sum_const_zero, and_self]
end PtsBilinear
end GroundTheory.Heights₂.Heights
