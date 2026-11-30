-- Prove2me | solution 1 for GlobalTheory.BadShare.Indep.rowUp_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:08:23.1218+00:00
-- url     : https://prove2.me/submissions/6378e0d0-32f5-44a2-a713-db520bd9ced5

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependent
import Theorems.hex_33.hex_cf.Thm_GlobalTheory_BadShare_Indep_inv_of_mul_closed
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_BadShare_Indep_rowUp_one
import Theorems.hex_cc.hex_52.Thm_GlobalTheory_BadShare_Indep_rowUp_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.Indep
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.BadShare.Indep
theorem _root_.solution (k : ℕ) (h : GG g N) (H : RowUp k h) : RowUp k h⁻¹ :=
  inv_of_mul_closed (RowUp k) (rowUp_one k) (rowUp_mul k) h H
end GlobalTheory.BadShare.Indep
