-- Prove2me | solution 1 for GlobalTheory.T.isOpen_isCompact_twoBlockParahoricSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:21:07.227708+00:00
-- url     : https://prove2.me/submissions/f5f36971-f34c-4c84-8668-d986984e5ea3

import Mathlib
import Definitions.hex_f4.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenIsCompactTwoBlockParahoricSubgroup
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_1c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenIsCompactTwoBlockParahoricSubgroupStatement
import Theorems.hex_7b.hex_d9.Thm_GlobalTheory_ParahoricOpenCompact_isOpen_isCompact_parahoric


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (A D : Type) [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D],
    IsOpen (parahoric k A D : Set (GL (A ⊕ D) k)) ∧ IsCompact (parahoric k A D : Set (GL (A ⊕ D) k)) := by
  first | exact @GlobalTheory.ParahoricOpenCompact.isOpen_isCompact_parahoric | exact GlobalTheory.ParahoricOpenCompact.isOpen_isCompact_parahoric | (intros; apply GlobalTheory.ParahoricOpenCompact.isOpen_isCompact_parahoric <;> assumption)
end _root_.GlobalTheory.T
