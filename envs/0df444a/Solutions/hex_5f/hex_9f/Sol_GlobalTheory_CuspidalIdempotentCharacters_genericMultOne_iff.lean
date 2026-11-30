-- Prove2me | solution 1 for GlobalTheory.CuspidalIdempotentCharacters.genericMultOne_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:41:56.756959+00:00
-- url     : https://prove2.me/submissions/9f20ee34-b4b0-4901-9534-067309ed2869

import Mathlib
import Definitions.hex_b5.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericMultiplicityOne
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
import Theorems.hex_66.hex_33.Thm_GlobalTheory_CuspidalIdempotentCharacters_isIndCuspChar_iff
import Theorems.hex_1c.hex_ca.Thm_GlobalTheory_CuspidalIdempotentCharacters_sum_eq_lvlSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspidalIdempotentCharacters
open Formalism.L2.DIV GlobalTheory.FinGL NumberField
namespace GlobalTheory.CuspidalIdempotentCharacters
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.GenericMultiplicityOne.GenericMultOne ↔ GlobalTheory.IndefiniteRowSideFullHecke.CuspidalInducedCharacter.OneWhittakerVector := by
  unfold GlobalTheory.IndefiniteRowSideFullHecke.GenericMultiplicityOne.GenericMultOne GlobalTheory.IndefiniteRowSideFullHecke.CuspidalInducedCharacter.OneWhittakerVector
  refine forall_congr' fun E => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun Pg =>
    forall_congr' fun r => forall_congr' fun K => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun s => forall_congr' fun ψ => forall_congr' fun _ => forall_congr' fun χ =>
    imp_congr (isIndCuspChar_iff Pg r s χ) ?_
  rw [← sum_eq_lvlSum (P0 Pg r ψ) χ]
end GlobalTheory.CuspidalIdempotentCharacters
