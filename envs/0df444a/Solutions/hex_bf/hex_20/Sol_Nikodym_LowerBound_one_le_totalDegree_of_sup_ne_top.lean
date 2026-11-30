-- Prove2me | solution 1 for Nikodym.LowerBound.one_le_totalDegree_of_sup_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:05:30.623884+00:00
-- url     : https://prove2.me/submissions/0aff8213-ba2c-4450-83e1-a2dc2202f1b0

import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_f2.hex_5f.Def_Nikodym_LowerBound_Algebra_ProperCut

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Polynomial Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {I : Ideal (MvPolynomial (Fin d) K)}
    {g : MvPolynomial (Fin d) K} (hg : g ∉ I) (hne : I ⊔ Ideal.span {g} ≠ ⊤) :
    1 ≤ g.totalDegree := by
  by_contra h
  have h0 : g.totalDegree = 0 := by omega
  have hgC : g = MvPolynomial.C (g.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp h0
  have hc : g.coeff 0 ≠ 0 := by
    intro hc
    rw [hc, MvPolynomial.C_0] at hgC
    exact hg (hgC ▸ I.zero_mem)
  refine hne (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g))
    ?_)
  rw [hgC]
  exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
end Nikodym.LowerBound
