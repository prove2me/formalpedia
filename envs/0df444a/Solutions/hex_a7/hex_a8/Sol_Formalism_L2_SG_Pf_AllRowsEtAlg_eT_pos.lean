-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsEtAlg.eT_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:21:39.146945+00:00
-- url     : https://prove2.me/submissions/e7a4c577-b077-4294-b039-63f3fb605216

import Mathlib
import Definitions.hex_fe.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsES
import Definitions.hex_b8.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtAlg
import Theorems.hex_82.hex_78.Thm_Formalism_L2_SG_Pf_AllRowsEtAlg_eT_idem
import Theorems.hex_f3.hex_2f.Thm_Formalism_L2_SG_Pf_AllRowsEtAlg_eT_inv
import Theorems.hex_ea.hex_67.Thm_Formalism_L2_SG_Pf_AllRowsEtAlg_posType_of
import Theorems.hex_f4.hex_a4.Thm_Formalism_L2_SG_Pf_kset_open
import Theorems.hex_40.hex_8d.Thm_PIW_HCFdeg_isCompact_Kset
import Theorems.hex_ab.hex_7c.Thm_PI_WAU_Cpt_isCompact_Kset
import Theorems.hex_8a.hex_9c.Thm_PI_WAU_kset_open


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsEtAlg
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsGA
  Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsES Formalism.L2.SG.Pf.unitaryCongruence
variable {D : D7} {X : HidaSetting D} (hS : Function.Surjective (rhoX X))
include hS
namespace Formalism.L2.SG.Pf.AllRowsEtAlg
theorem _root_.solution (S : Set (Tup2 D)) : X.B.I.IsPosType (eT X S) := by
  exact posType_of X.B.I X.B.μf (isLocallyConstant_eT X S).continuous (PI.WAU.Cpt.isCompact_Kset X.B.I)
    (PI.WAU.kset_open X.B.I) (fun x hx => by_contra fun h => hx (eT_of_not_mem X S h)) (eT_idem hS S)
    (eT_inv hS S)
end Formalism.L2.SG.Pf.AllRowsEtAlg
