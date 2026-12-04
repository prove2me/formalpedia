-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr.wf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:43:32.309499+00:00
-- url     : https://prove2.me/submissions/288dcfd5-8bea-4196-8dc2-3a9c557669fc

import Mathlib
import Definitions.hex_7b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfA
import Definitions.hex_f1.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfB
import Theorems.hex_50.hex_9b.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_swapJ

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
theorem _root_.solution (i : Fin k) (a : Fin r) : hJ ε (F.wb i) (F.fd a) = 0 := by
  rw [swapJ (F.fw a i), star_zero]
end Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr
