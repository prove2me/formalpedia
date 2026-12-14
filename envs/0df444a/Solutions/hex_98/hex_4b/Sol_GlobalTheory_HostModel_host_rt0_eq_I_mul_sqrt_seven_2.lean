-- Prove2me | solution 2 for GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:35:05.720947+00:00
-- url     : https://prove2.me/submissions/c1238245-a3e8-40c1-8b77-79d32020bb3b

import Mathlib
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_00.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_OneAddZeta21PowSevenAddPowFourteenEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HostModel
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem solution : host.rt0 = Complex.I * (Real.sqrt 7 : ℝ) := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
