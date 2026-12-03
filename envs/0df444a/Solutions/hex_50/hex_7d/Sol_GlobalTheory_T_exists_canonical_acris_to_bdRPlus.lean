-- Prove2me | solution 1 for GlobalTheory.T.exists_canonical_acris_to_bdRPlus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:52:43.460944+00:00
-- url     : https://prove2.me/submissions/40404d94-7799-4146-a6f7-0d161d993b0b

import Mathlib
import Definitions.hex_7f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCanonicalAcrisToBdRPlus
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_04.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCanonicalAcrisToBdRPlusStatement
import Theorems.hex_a6.hex_23.Thm_GlobalTheory_MemLoc_exists_isCrisP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], ∃ j : Per.Acris l →+* Per.BdRp l, IsCrisP j := by
  first | exact @GlobalTheory.MemLoc.exists_isCrisP | exact GlobalTheory.MemLoc.exists_isCrisP | (intros; apply GlobalTheory.MemLoc.exists_isCrisP <;> assumption)
end _root_.GlobalTheory.T
