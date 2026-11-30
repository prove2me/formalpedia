-- Prove2me | solution 1 for Formalism.L2.Th1.B.Det.partialDeriv_inVar_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T22:13:22.817891+00:00
-- url     : https://prove2.me/submissions/5099ffa9-c7dd-4e88-9895-c7a8ee37a0fd

import Mathlib
import Definitions.hex_59.hex_19.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalA
import Definitions.hex_33.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementD
import Definitions.hex_22.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_Wp3ApplyEqSqMulSubSqMul
import Theorems.hex_e1.hex_36.Thm_Formalism_L2_Th1_B_Det_pderiv_series_at_variable
import Theorems.hex_46.hex_d4.Thm_Formalism_L2_Th1_B_Add0_pderiv_series_at_variable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Det
open Formalism.InvariantFactorPaths.G7 (at1)
variable {K : Type} [Field K] [CharZero K]
local notation "A3" => MvPowerSeries (Fin 3) K
namespace Formalism.L2.Th1.B.Det
theorem _root_.solution (x : Fin 3) (f : PowerSeries K) : pd x (at1 x f : A3) = at1 x (dz f) := by
  rw [pderiv_series_at_variable, show pd x (MvPowerSeries.X x : A3) = 1 from MvPowerSeries.pderiv_X_self, mul_one]
end Formalism.L2.Th1.B.Det
