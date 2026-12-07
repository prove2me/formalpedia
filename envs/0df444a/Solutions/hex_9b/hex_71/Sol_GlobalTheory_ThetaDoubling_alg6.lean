-- Prove2me | solution 1 for GlobalTheory.ThetaDoubling.alg6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:29:34.545808+00:00
-- url     : https://prove2.me/submissions/5484279c-6cb8-4d13-a5fa-c60f1f43fc90

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_34.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTateMetricPeriodFormula
import Theorems.hex_95.hex_0f.Thm_GlobalTheory_IsAnalyticGroupChart_exp_log
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
open GlobalTheory.Points (PtsOver)
open MonObj
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaDoubling
variable {k : Type} [CommRing k] {S : Scheme.{0}} {p : S ⟶ Sp k}
namespace GlobalTheory.ThetaDoubling
theorem _root_.solution {Fa Fb Xv : ℂ} {φa φb ua ub : ℝ} (hX : Xv ≠ 0) (hFa : Fa ≠ 0)
    (h : 4 * φa + 4 * ua = φb + ub + Real.log (‖Xv‖ ^ 2)) :
    ‖Fb‖ ^ 2 * Real.exp (-φb) * Real.exp (-ub) =
      (‖Fa‖ ^ 2 * Real.exp (-φa) * Real.exp (-ua)) ^ 4 * ‖Xv * Fb / Fa ^ 4‖ ^ 2 := by
  have hX2 : 0 < ‖Xv‖ ^ 2 := by positivity
  have key : Real.exp (-φb) * Real.exp (-ub) = Real.exp (-φa) ^ 4 * Real.exp (-ua) ^ 4 * ‖Xv‖ ^ 2 := by
    rw [← Real.exp_log hX2, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
      ← Real.exp_add]
    congr 1
    push_cast
    linarith
  have hFa' : ‖Fa‖ ≠ 0 := norm_ne_zero_iff.2 hFa
  calc ‖Fb‖ ^ 2 * Real.exp (-φb) * Real.exp (-ub) = ‖Fb‖ ^ 2 * (Real.exp (-φb) * Real.exp (-ub)) := by ring
    _ = ‖Fb‖ ^ 2 * (Real.exp (-φa) ^ 4 * Real.exp (-ua) ^ 4 * ‖Xv‖ ^ 2) := by rw [key]
    _ = _ := by
      rw [norm_div, norm_mul, norm_pow]
      field_simp
end GlobalTheory.ThetaDoubling
