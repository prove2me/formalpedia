-- Prove2me | solution 1 for PositivityTheory.Xgp.per_cell.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:40:54.28525+00:00
-- url     : https://prove2.me/submissions/895320dc-76d8-457e-ad9e-d1310f3cc564

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Definitions.hex_11.hex_17.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerCell
import Theorems.hex_e8.hex_e6.Thm_PositivityTheory_Xgp_per_cell_zMat_zero
import Theorems.hex_4e.hex_bf.Thm_ReciprocityTheory_AnForm_P_zMat_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.per_cell
variable {N : ℕ}
namespace PositivityTheory.Xgp.per_cell
theorem _root_.solution (b₀ U : Matrix (Fin N) (Fin N) ℂ) (hb : b₀.BlockTriangular id) (hd : IsUnit b₀.det)
    (hU : U.BlockTriangular id) (z : Pairs N → ℂ) :
    z = 0 ↔ (b₀⁻¹ * (zMat N z * b₀ + U)).BlockTriangular id := by
  let _ := Matrix.invertibleOfIsUnitDet b₀ hd
  have hi : b₀⁻¹.BlockTriangular id := blockTriangular_inv_of_blockTriangular hb
  constructor
  · rintro rfl
    rw [zMat_zero, Matrix.zero_mul, zero_add]
    exact hi.mul hU
  · intro h
    have h1 : ((b₀ * (b₀⁻¹ * (zMat N z * b₀ + U)) - U) * b₀⁻¹).BlockTriangular id := ((hb.mul h).sub hU).mul hi
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hd, add_sub_cancel_right,
      Matrix.mul_nonsing_inv_cancel_right _ _ hd] at h1
    funext p
    have := h1 (show id p.1.1 < id p.1.2 from p.2)
    rw [zMat_apply, dif_pos p.2] at this
    exact this
end PositivityTheory.Xgp.per_cell
