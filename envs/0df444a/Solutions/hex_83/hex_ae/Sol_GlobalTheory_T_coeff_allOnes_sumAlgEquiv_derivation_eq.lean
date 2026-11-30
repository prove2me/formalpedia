-- Prove2me | solution 1 for GlobalTheory.T.coeff_allOnes_sumAlgEquiv_derivation_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:26:46.438883+00:00
-- url     : https://prove2.me/submissions/a26c7020-c8ac-4c85-93a4-4093f8b6fbb6

import Mathlib
import Definitions.hex_b9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffAllOnesSumAlgEquivMkDerivation
import Mathlib
import Definitions.hex_01.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffAllOnesSumAlgEquivMkDerivationStatement
import Theorems.hex_f2.hex_72.Thm_GlobalTheory_coeff_allOnes_sumAlgEquiv_mkDerivation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {σ : Type} {L : ℕ} (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ)) (b : MvPolynomial (Fin L ⊕ σ) ℂ), MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin L => (1 : ℕ)) (MvPolynomial.sumAlgEquiv ℂ (Fin L) σ (MvPolynomial.mkDerivation ℂ (Sum.elim (fun _ : Fin L => (0 : MvPolynomial (Fin L ⊕ σ) ℂ)) (fun v : σ => MvPolynomial.rename Sum.inr (D (MvPolynomial.X v)))) b)) = D (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin L => (1 : ℕ)) (MvPolynomial.sumAlgEquiv ℂ (Fin L) σ (b))) := by
  first | exact @GlobalTheory.coeff_allOnes_sumAlgEquiv_mkDerivation | exact GlobalTheory.coeff_allOnes_sumAlgEquiv_mkDerivation | (intros; apply GlobalTheory.coeff_allOnes_sumAlgEquiv_mkDerivation <;> assumption)
end _root_.GlobalTheory.T
