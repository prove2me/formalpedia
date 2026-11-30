-- Prove2me | solution 1 for GlobalTheory.T.exists_multilinear_form_of_pic_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:47:35.490456+00:00
-- url     : https://prove2.me/submissions/b5336936-f9de-42f0-ac61-641ebe5b5bcf

import Mathlib
import Definitions.hex_56.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMultilinearFormOfPicTorsion
import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_63.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMultilinearFormOfPicTorsionStatement
import Theorems.hex_db.hex_d8.Thm_GlobalTheory_PicTorsionForm_exists_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B : Type) [CommRing B] (q : ℕ) (c : CommRing.Pic B), c ^ q = 1 → ∃ φ : MultilinearMap B (fun _ : Fin q => CommRing.Pic.AsModule c) B, ∀ p : Ideal B, p.IsPrime → ∃ e : CommRing.Pic.AsModule c, φ (fun _ => e) ∉ p := by
  first | exact @GlobalTheory.PicTorsionForm.exists_form | exact GlobalTheory.PicTorsionForm.exists_form | (intros; apply GlobalTheory.PicTorsionForm.exists_form <;> assumption)
end _root_.GlobalTheory.T
