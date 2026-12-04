-- Prove2me | solution 2 for Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr.zd_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:06:55.858195+00:00
-- url     : https://prove2.me/submissions/c079649a-f4a5-4450-824b-553f667159e6

import Mathlib
import Definitions.hex_7b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfA
import Definitions.hex_f1.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfB
import Theorems.hex_f5.hex_17.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_zd_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.PtRepPf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {n : ℕ} (ε : Fin n → Bool)
variable {ε}
open Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr
variable {r k : ℕ} (F : Fr ε r k)
namespace Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr
theorem _root_.solution (i : Fin k) : hJ ε F.zd (F.wb i) = 0 := by
  rw [F.zd_left, F.zw, mul_zero]
end Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr
