-- Prove2me | solution 1 for GlobalTheory.T.exists_galois_lift_residue_congruence_padic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:28:51.246138+00:00
-- url     : https://prove2.me/submissions/18a17f1c-7ad9-47cd-8892-fc343ac7c015

import Mathlib
import Definitions.hex_4c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisLiftResidueCongruencePadic
import Mathlib
import Definitions.hex_f2.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisLiftResidueCongruencePadicStatement
import Theorems.hex_4c.hex_5f.Thm_GlobalTheory_ResidueLift_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (L : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] L] (J : Type) (a b : J → PadicAlgCl l), (∀ j, ‖a j‖ ≤ 1) → (∀ j, ‖b j‖ ≤ 1) → (∀ p : MvPolynomial J (PadicAlgCl l), (∀ n, p.coeff n ∈ L ∧ ‖p.coeff n‖ ≤ 1) → (‖MvPolynomial.eval a p‖ < 1 ↔ ‖MvPolynomial.eval b p‖ < 1)) → ∃ g : PadicAlgCl l ≃ₐ[L] PadicAlgCl l, ∀ j, ‖g (a j) - b j‖ < 1 := by
  first | exact @GlobalTheory.ResidueLift.main | exact GlobalTheory.ResidueLift.main | (intros; apply GlobalTheory.ResidueLift.main <;> assumption)
end _root_.GlobalTheory.T
