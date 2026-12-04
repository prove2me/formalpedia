-- Prove2me | solution 1 for GlobalTheory.OrbitSum.rhX_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:18:48.104149+00:00
-- url     : https://prove2.me/submissions/195d30d1-a4aa-49f7-bea6-0307bf96aa93

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_90.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralInvariantChartSetLeMulFundamentalSet
import Definitions.hex_df.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableSetSatFrames
import Definitions.hex_9b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MulSgnMatMulConjTranspose
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsMixedProj
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_e2.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfB
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_88.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumExpPotentialUniformBound
import Theorems.hex_a2.hex_55.Thm_GlobalTheory_OrbitSum_norm_lminor_inv
import Theorems.hex_13.hex_e4.Thm_GlobalTheory_MinorRatioNear_isometry_of_orth
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_e4.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_det_ne_of_orth
import Theorems.hex_c2.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_norm_dmin_orth
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory
open scoped ENNReal Matrix
open GlobalTheory GlobalTheory.OrbitSum
open GlobalTheory.MinorRatioNear
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.OrbitSum
theorem _root_.solution (X : Data E r) {x y : Frame X.Ψ r} (hx : IsOrth X x) (hy : IsOrth X y) :
    GlobalTheory.Up.rhX X x y = GlobalTheory.Up.rhX X y x := by
  unfold GlobalTheory.Up.rhX
  congr 2
  refine Finset.prod_congr rfl fun τ _ => ?_
  have hux : IsUnit (mat x τ).det := (ExF.det_ne_of_orth X hx τ).isUnit
  have e : (mat y τ)⁻¹ * mat x τ = ((mat x τ)⁻¹ * mat y τ)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hux]
  rw [IC.norm_dmin_orth X hx, IC.norm_dmin_orth X hy, e,
    norm_lminor_inv X.p0_le (isometry_of_orth X hx hy τ)]
end GlobalTheory.OrbitSum
