-- Prove2me | solution 1 for BrownOzawa41.FourierModel.positive
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:33:44.605328+00:00
-- url     : https://prove2.me/submissions/505b464d-1bef-4eb4-b2c4-1818ffed793e

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Definitions.hex_93.hex_9c.Def_BrownOzawa_BrownOzawa41
import Theorems.hex_e8.hex_6c.Thm_BrownOzawa41_parseval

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
theorem solution {x : B} (hx : 0 ≤ x) : 0 ≤ M.E x := by
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hx
  exact (mul_star_self_nonneg _).trans (M.bound y 1)
