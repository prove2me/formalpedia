-- Prove2me | solution 1 for Nikodym.LowerBound.homogeneousComponent_mul_of_isHomogeneous_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:19:01.76368+00:00
-- url     : https://prove2.me/submissions/cfb03a91-7b5a-4080-a9b9-d6382d28e171

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ R : Type*} [CommSemiring R]
namespace Nikodym.LowerBound
theorem _root_.solution {y : MvPolynomial σ R} {e : ℕ}
    (hy : y.IsHomogeneous e) (c : MvPolynomial σ R) (m : ℕ) :
    homogeneousComponent (m + e) (c * y) = homogeneousComponent m c * y := by
  classical
  ext d
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  have key : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal d, coeff x.2 y ≠ 0 →
      (d.degree = m + e ↔ x.1.degree = m) := by
    intro x hx hb
    have hx2 : x.2.degree = e := by
      rw [Finsupp.degree_eq_weight_one]
      exact hy hb
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hsum := congrArg Finsupp.degree hx
    rw [map_add, hx2] at hsum
    omega
  split_ifs with hd
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [coeff_homogeneousComponent]
    by_cases hb : coeff x.2 y = 0
    · simp [hb]
    · rw [if_pos ((key x hx hb).mp hd)]
  · symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [coeff_homogeneousComponent]
    by_cases hb : coeff x.2 y = 0
    · simp [hb]
    · rw [if_neg (fun h ↦ hd ((key x hx hb).mpr h)), zero_mul]
end Nikodym.LowerBound
