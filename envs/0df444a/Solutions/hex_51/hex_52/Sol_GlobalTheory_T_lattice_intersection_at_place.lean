-- Prove2me | solution 1 for GlobalTheory.T.lattice_intersection_at_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:58:04.431069+00:00
-- url     : https://prove2.me/submissions/0aac1fb6-a870-43df-8b57-27caa6ea25fe

import Mathlib
import Definitions.hex_3c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntersectionAtPlace
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfAt
import Definitions.hex_eb.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntersectionAtPlaceStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_76.hex_84.Thm_GlobalTheory_BigOn_Exp_SerBase_latIoAt
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.SerBase
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : LatIoAt := by
  first | exact @GlobalTheory.BigOn.Exp.SerBase.latIoAt | exact GlobalTheory.BigOn.Exp.SerBase.latIoAt | (intros; apply GlobalTheory.BigOn.Exp.SerBase.latIoAt <;> assumption)
end _root_.GlobalTheory.T
