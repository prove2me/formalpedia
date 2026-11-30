-- Prove2me | solution 1 for GlobalTheory.TestLat.slope_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:48:10.00895+00:00
-- url     : https://prove2.me/submissions/99581063-69fa-4c3c-8eb7-94e82b59b27f

import Mathlib
import Definitions.hex_70.hex_bc.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_SlopeE
import Definitions.hex_69.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MaxSlopeSumWeylAndDualWeylLatticesLeStatement
import Definitions.hex_72.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MaxSlopeDualSumWeylLatticesLeStatement
import Definitions.hex_94.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefGramSelfDualAfterFieldEmbeddingStatement
import Definitions.hex_84.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlopeEHolds
import Theorems.hex_3b.hex_56.Thm_GlobalTheory_TestLat_slopeK_holds
import Theorems.hex_53.hex_4a.Thm_GlobalTheory_TestLat_slopeE_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.TestLat
namespace GlobalTheory.TestLat
theorem _root_.solution : GlobalTheory.TestLat.SlopeK ∧ GlobalTheory.TestLat.SlopeE := ⟨slopeK_holds, slopeE_holds⟩
end GlobalTheory.TestLat
