-- Prove2me | solution 1 for GlobalTheory.T.exists_permMatrix_rep_parabolic_doubleCoset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:47:02.636524+00:00
-- url     : https://prove2.me/submissions/0b7a89f8-b15f-459e-8ba9-495983a08e87

import Mathlib
import Definitions.hex_c9.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermMatrixRepParabolicDoubleCoset
import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_d9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermMatrixRepParabolicDoubleCosetStatement
import Theorems.hex_47.hex_e4.Thm_GlobalTheory_FinGL_Bruhat_exists_perm_rep_blockTri


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.Parabolic GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (r : ℕ) (b b' : Fin r → ℕ), Monotone b → Monotone b' → ∀ g : GL (Fin r) F, ∃ (w : Equiv.Perm (Fin r)) (p' : blockTri (κ := F) b') (p : blockTri (κ := F) b), g = (p' : GL (Fin r) F) * permGL F w * (p : GL (Fin r) F) := by
  first | exact @GlobalTheory.FinGL.Bruhat.exists_perm_rep_blockTri | exact GlobalTheory.FinGL.Bruhat.exists_perm_rep_blockTri | (intros; apply GlobalTheory.FinGL.Bruhat.exists_perm_rep_blockTri <;> assumption)
end _root_.GlobalTheory.T
