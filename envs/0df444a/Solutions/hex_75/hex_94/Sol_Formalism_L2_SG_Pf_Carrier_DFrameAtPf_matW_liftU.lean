-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.DFrameAtPf.matW_liftU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:27:03.376752+00:00
-- url     : https://prove2.me/submissions/4330838e-a492-4f10-9dd7-734e84935ed9

import Mathlib
import Definitions.hex_d8.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJoint
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_38.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DFrameAtPfB
import Definitions.hex_34.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DFrameAtPf
import Theorems.hex_2d.hex_e1.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_liftU_mulVec
import Theorems.hex_a7.hex_b3.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_wCoord_liftM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut.PtRepPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.Carrier.DFrameAtPf
namespace Formalism.L2.SG.Pf.Carrier.DFrameAtPf
theorem _root_.solution {n k : ℕ} {ε : Fin n → Bool} (wb : Fin k → Fin n → ℂ)
    (hon : ∀ i j, hJ ε (wb i) (wb j) = if i = j then 1 else 0)
    (U : Matrix (Fin k) (Fin k) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin k) ℂ) :
    (Matrix.of fun a b => hJ ε (wb a) (uMat (liftU wb hon U hU) *ᵥ wb b)) = U := by
  ext a b
  rw [Matrix.of_apply, liftU_mulVec]
  have h1 := congrFun (wCoord_liftM hon U (wb b)) a
  have h2 : wCoord ε wb (wb b) = Pi.single b 1 := by
    funext i
    show hJ ε (wb i) (wb b) = _
    rw [hon, Pi.single_apply]
  rw [h2, mulVec_single_one] at h1
  exact h1
end Formalism.L2.SG.Pf.Carrier.DFrameAtPf
