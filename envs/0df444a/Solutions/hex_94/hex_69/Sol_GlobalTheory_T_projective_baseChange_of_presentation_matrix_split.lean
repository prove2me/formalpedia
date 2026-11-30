-- Prove2me | solution 1 for GlobalTheory.T.projective_baseChange_of_presentation_matrix_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:37:49.361829+00:00
-- url     : https://prove2.me/submissions/e04100da-a294-4210-99d3-05d05550cddf

import Mathlib
import Definitions.hex_f7.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBaseChangeOfPresentationMatrixSplit
import Mathlib
import Definitions.hex_7f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBaseChangeOfPresentationMatrixSplitStatement
import Theorems.hex_2a.hex_8a.Thm_GlobalTheory_projective_baseChange_of_presentation_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R B M : Type) [CommRing R] [CommRing B] [Algebra R B] [AddCommGroup M]
    [Module R M] (n m : ℕ) (π : (Fin n → R) →ₗ[R] M), Function.Surjective π →
    ∀ (r : Fin m → Fin n → R), Submodule.span R (Set.range r) = LinearMap.ker π →
    ∀ (v : Fin n → Fin n → B) (w : Fin n → Fin m → B),
    (∀ b l, ∑ a, algebraMap R B (r b a) * v a l = 0) →
    (∀ a l, v a l = (if a = l then 1 else 0) + ∑ b, w a b * algebraMap R B (r b l)) →
    Module.Projective B (B ⊗[R] M) := by
  first | (exact @GlobalTheory.projective_baseChange_of_presentation_split) | (exact GlobalTheory.projective_baseChange_of_presentation_split) | (intros; apply GlobalTheory.projective_baseChange_of_presentation_split <;> assumption)
end _root_.GlobalTheory.T
