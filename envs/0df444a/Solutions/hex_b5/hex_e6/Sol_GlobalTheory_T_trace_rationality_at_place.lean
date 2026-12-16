-- Prove2me | solution 1 for GlobalTheory.T.trace_rationality_at_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:01:09.574423+00:00
-- url     : https://prove2.me/submissions/718b17fd-5012-444d-bd78-19fddf3dea08

import Mathlib
import Definitions.hex_1d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceRationalityAtPlace
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfAt
import Definitions.hex_30.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceRationalityAtPlaceStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ec.hex_1f.Thm_GlobalTheory_BigOn_Exp_SerBase_traceOfAt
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
theorem _root_.solution : TraceOfAt := by
  first | exact @GlobalTheory.BigOn.Exp.SerBase.traceOfAt | exact GlobalTheory.BigOn.Exp.SerBase.traceOfAt | (intros; apply GlobalTheory.BigOn.Exp.SerBase.traceOfAt <;> assumption)
end _root_.GlobalTheory.T
