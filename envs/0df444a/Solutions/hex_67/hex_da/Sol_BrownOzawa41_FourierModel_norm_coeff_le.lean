-- Prove2me | solution 1 for BrownOzawa41.FourierModel.norm_coeff_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:31.449074+00:00
-- url     : https://prove2.me/submissions/13e6ac72-6a22-4661-bb8e-48da1eae05e2

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Definitions.hex_93.hex_9c.Def_BrownOzawa_BrownOzawa41
import Theorems.hex_e8.hex_6c.Thm_BrownOzawa41_parseval
import Theorems.hex_62.hex_67.Thm_BrownOzawa41_FourierModel_positive
import Theorems.hex_73.hex_77.Thm_BrownOzawa41_FourierModel_unital

section
noncomputable section
namespace BrownOzawa41
open SkewMonoidAlgebra
variable {G A : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]

section Order
variable [PartialOrder A] [StarOrderedRing A]

theorem coefficient_bound (x : SkewMonoidAlgebra A G) (g : G) :
    x.coeff g * star (x.coeff g) ≤ expect (x * adj x) := by
  rw [parseval]
  by_cases hg : g ∈ x.support
  · exact Finset.single_le_sum (f := fun i => x.coeff i * star (x.coeff i))
      (fun i _ => mul_star_self_nonneg _) hg
  · have hz : x.coeff g = 0 := by simpa [mem_support_iff] using hg
    rw [hz, zero_mul]
    exact Finset.sum_nonneg fun _ _ => mul_star_self_nonneg _

end Order
section Completion
variable {B : Type*} [CStarAlgebra B]

namespace FourierModel
variable (M : FourierModel G A B)

variable [PartialOrder A] [StarOrderedRing A]

theorem bound (x : B) (g : G) : M.c g x * star (M.c g x) ≤ M.E (x * star x) := by
  refine M.dense.induction_on x ?_ ?_
  · exact isClosed_le ((M.c g).continuous.mul (M.c g).continuous.star)
      (M.E.continuous.comp (continuous_id.mul continuous_id.star))
  · intro y
    rw [M.coeff, ← M.adjoint, ← map_mul, eval]
    exact coefficient_bound y g

variable [PartialOrder B] [StarOrderedRing B]

end FourierModel
end Completion
end BrownOzawa41
end

open BrownOzawa41
open SkewMonoidAlgebra
variable {G A : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
variable {B : Type*} [CStarAlgebra B]
open BrownOzawa41.FourierModel
variable (M : FourierModel G A B)
variable [PartialOrder A] [StarOrderedRing A]
variable [PartialOrder B] [StarOrderedRing B]
theorem solution (x : B) (g : G) : ‖M.c g x‖ ≤ ‖x‖ := by
  have mono : Monotone M.E := by
    intro a b hab
    have := M.positive (sub_nonneg.mpr hab)
    rwa [map_sub, sub_nonneg] at this
  have h : ‖M.E (x * star x)‖ ≤ ‖x * star x‖ := by
    have h1 := mono (IsSelfAdjoint.le_algebraMap_norm_self (a := x * star x)
      (.of_nonneg (mul_star_self_nonneg x)))
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul, M.unital,
        Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one] at h1
    exact (CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg _)
      (M.positive (mul_star_self_nonneg x))).mpr h1
  have hh := (CStarAlgebra.norm_le_norm_of_nonneg_of_le
    (mul_star_self_nonneg _) (M.bound x g)).trans h
  rw [CStarRing.norm_self_mul_star, CStarRing.norm_self_mul_star] at hh
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hh)
