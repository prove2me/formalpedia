-- Prove2me | solution 1 for Nikodym.LowerBound.hilbert_eq_card_standardLE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:54:07.283136+00:00
-- url     : https://prove2.me/submissions/9e8bde34-e2c3-4a64-ae7e-49c86672ff7b

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Theorems.hex_6a.hex_5c.Thm_Nikodym_LowerBound_restrictionSpace_eq_span_standardLE
import Theorems.hex_4a.hex_34.Thm_Nikodym_LowerBound_linearIndependent_standardLE

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ) :
    hilbert I t = (standardLE I t).card := by
  have himg : (fun α ↦ Ideal.Quotient.mk I (monomial α (1 : K))) '' ↑(standardLE I t) =
      Set.range (fun α : standardLE I t ↦
        Ideal.Quotient.mk I (monomial (α : Fin d →₀ ℕ) (1 : K))) :=
    (Set.image_eq_range _ _).trans rfl
  rw [hilbert, restrictionSpace_eq_span_standardLE, himg,
    finrank_span_eq_card (linearIndependent_standardLE I t), Fintype.card_coe]
end Nikodym.LowerBound
