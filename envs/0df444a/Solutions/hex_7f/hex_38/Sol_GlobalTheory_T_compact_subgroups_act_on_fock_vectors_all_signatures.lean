-- Prove2me | solution 1 for GlobalTheory.T.compact_subgroups_act_on_fock_vectors_all_signatures
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:20:14.613081+00:00
-- url     : https://prove2.me/submissions/93e7db37-d386-4667-a785-4074306e87f6

import Mathlib
import Definitions.hex_f9.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignatures
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_5a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignaturesStatement
import Theorems.hex_f5.hex_c5.Thm_GlobalTheory_CompactFockAction_compactFockAll


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, GlobalTheory.ChainFr.CompactFockAll D := by
  first | exact @GlobalTheory.CompactFockAction.compactFockAll | exact GlobalTheory.CompactFockAction.compactFockAll | (intros; apply GlobalTheory.CompactFockAction.compactFockAll <;> assumption)
end _root_.GlobalTheory.T
