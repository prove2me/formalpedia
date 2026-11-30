-- Prove2me | solution 1 for Nikodym.LowerBound.coe_eq_sum_repr_span_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:10:59.188858+00:00
-- url     : https://prove2.me/submissions/3e006a93-4bc4-4182-8453-4996e809ddb7

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
namespace Nikodym.LowerBound
theorem _root_.solution {S R : Type*} [Ring S] [AddCommGroup R] [Module S R]
    {ι : Type*} [Fintype ι] {r : ι → R} (hli : LinearIndependent S r)
    (m : Submodule.span S (Set.range r)) :
    (m : R) = ∑ i, (Module.Basis.span hli).repr m i • r i := by
  conv_lhs => rw [← (Module.Basis.span hli).sum_repr m]
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul, Module.Basis.coe_span_apply]
end Nikodym.LowerBound
