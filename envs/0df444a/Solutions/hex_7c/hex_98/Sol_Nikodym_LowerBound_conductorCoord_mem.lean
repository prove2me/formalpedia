-- Prove2me | solution 1 for Nikodym.LowerBound.conductorCoord_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:23:09.077266+00:00
-- url     : https://prove2.me/submissions/4bf583db-ea6f-408a-962f-dcdbd154e78c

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
variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R] {ι : Type*} [Fintype ι]
  {r : ι → R} (hli : LinearIndependent S r) {c : S}
  (hc : ∀ x : R, c • x ∈ Submodule.span S (Set.range r))
omit [Fintype ι]
namespace Nikodym.LowerBound
theorem _root_.solution {I : Ideal S} {x : R} (hx : ∀ i, conductorCoord hli hc x i ∈ I)
    (j i : ι) : conductorCoord hli hc (c • x * r j) i ∈ I := by
  have h1 : c • x = (conductorCoord hli hc x).sum fun l s ↦ s • r l := by
    have h := congrArg Subtype.val
      ((Module.Basis.span hli).linearCombination_repr ⟨c • x, hc x⟩)
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at h
    simp only [Submodule.coe_smul, Module.Basis.coe_span_apply] at h
    exact h.symm
  have h2 : c • x * r j = (conductorCoord hli hc x).sum fun l s ↦ s • (r l * r j) := by
    rw [h1, Finsupp.sum_mul]
    simp_rw [smul_mul_assoc]
  rw [h2, map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
  refine Ideal.sum_mem _ fun l _ ↦ ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact I.mul_mem_right _ (hx l)
end Nikodym.LowerBound
