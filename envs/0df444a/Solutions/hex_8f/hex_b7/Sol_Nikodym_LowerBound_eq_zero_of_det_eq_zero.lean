-- Prove2me | solution 1 for Nikodym.LowerBound.eq_zero_of_det_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:10:55.940135+00:00
-- url     : https://prove2.me/submissions/5936a9cf-915c-40ba-80f6-c6911afb59fb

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
theorem _root_.solution {S R : Type*} [CommRing S] [IsDomain S] [CommRing R] [IsDomain R]
    [Algebra S R] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → R}
    (hli : LinearIndependent S r) {u : R} {A : Matrix ι ι S}
    (hA : ∀ j, u * r j = ∑ i, A i j • r i) (hdet : A.det = 0) : u = 0 := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hm : ∑ j, v j • r j ≠ 0 := fun h ↦
    hv0 (funext fun j ↦ Fintype.linearIndependent_iff.mp hli v h j)
  have hzero : u * ∑ j, v j • r j = 0 := by
    have hcoord : ∀ i, ∑ j, v j * A i j = 0 := fun i ↦ by
      have := congrFun hv i
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      simpa only [mul_comm] using this
    calc u * ∑ j, v j • r j = ∑ j, v j • (u * r j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ (mul_smul_comm _ _ _)
      _ = ∑ j, ∑ i, (v j * A i j) • r i := by
          simp_rw [hA, Finset.smul_sum, smul_smul]
      _ = ∑ i, (∑ j, v j * A i j) • r i := by
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_smul]
      _ = 0 := by simp [hcoord]
  exact (mul_eq_zero.mp hzero).resolve_right hm
end Nikodym.LowerBound
