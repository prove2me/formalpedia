-- Prove2me | solution 1 for GlobalTheory.EX.DQ.Model.qd_setDiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:59:51.603216+00:00
-- url     : https://prove2.me/submissions/99a43e29-875d-4501-a090-a4e6d82e348f

import Mathlib
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
import Theorems.hex_62.hex_29.Thm_GlobalTheory_EX_DQ_Model_tup_setDiv
import Theorems.hex_bb.hex_d2.Thm_GlobalTheory_EX_DQ_Model_mt_setDiv
import Theorems.hex_c6.hex_77.Thm_GlobalTheory_EX_DQ_Model_conj_setDiv
import Theorems.hex_2b.hex_0d.Thm_GlobalTheory_EX_DQ_Model_good_setDiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.DQ GlobalTheory.EX.DQ.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB NumberField
namespace GlobalTheory.EX.DQ.Model
theorem _root_.solution (D : D7) (O : Obj D) (N) (h) : QD (setDiv D N h) (O.tr N h) ↔ QD D O :=
  and_congr (tup_setDiv D N h) (and_congr (and_congr (conj_setDiv D O N h)
    (exists_congr fun N0 => exists_congr fun S => good_setDiv D O N h N0 S)) (mt_setDiv D N h))
end GlobalTheory.EX.DQ.Model
