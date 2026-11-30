-- Prove2me | solution 1 for Nikodym.LowerBound.restrictionSpace_eq_span_standardLE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:46:08.750868+00:00
-- url     : https://prove2.me/submissions/025f4587-3def-40a9-acc0-4b7cba48dd37

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Theorems.hex_ef.hex_8e.Thm_Nikodym_LowerBound_mk_mem_span_standard
import Theorems.hex_60.hex_ad.Thm_Nikodym_LowerBound_mem_standardLE
import Theorems.hex_a9.hex_d5.Thm_Nikodym_LowerBound_coe_standardLE
import Theorems.hex_a1.hex_7a.Thm_Nikodym_LowerBound_exists_repr_of_mem_restrictionSpace
import Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff
import Theorems.hex_8c.hex_ac.Thm_Nikodym_LowerBound_mem_restrictionSpace_mk


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ) :
    restrictionSpace I t = Submodule.span K
      ((fun α ↦ Ideal.Quotient.mk I (monomial α (1 : K))) '' ↑(standardLE I t)) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨f, hf, rfl⟩ := exists_repr_of_mem_restrictionSpace hv
    rw [coe_standardLE]
    exact mk_mem_span_standard I t f (mem_restrictTotalDegree_iff.mp hf)
  · rw [Submodule.span_le]
    rintro _ ⟨α, hα, rfl⟩
    exact mem_restrictionSpace_mk
      ((totalDegree_monomial_le α 1).trans (mem_standardLE.mp hα).2)
end Nikodym.LowerBound
