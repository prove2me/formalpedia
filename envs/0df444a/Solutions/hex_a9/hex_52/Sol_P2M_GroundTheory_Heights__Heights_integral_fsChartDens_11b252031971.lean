-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_integral_fsChartDens_11b252031971
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:28:12.202051+00:00
-- url     : https://prove2.me/submissions/128db629-8e5f-4e20-b596-5ec1b7c6315b

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPlaneSliceMass
import Definitions.hex_af.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyChartDensity
import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPlaneSliceMass
import Theorems.hex_bd.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gaM_integral_fsDens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology ComplexSets
open scoped ContDiff Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (e : ℕ) : ∫ y, fsChartDens e y = 1 := by
  have h : fsChartDens e = fun y => ((e.factorial : ℝ) / Real.pi ^ e) *
      ((1 + ∑ i, ‖y i‖ ^ 2) ^ (e + 1))⁻¹ := by
    funext y
    rw [fsChartDens, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [h, integral_const_mul, ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gaM_integral_fsDens]
  have : (e.factorial : ℝ) ≠ 0 := by positivity
  have : Real.pi ^ e ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  field_simp
end GroundTheory.Heights₂.Heights
