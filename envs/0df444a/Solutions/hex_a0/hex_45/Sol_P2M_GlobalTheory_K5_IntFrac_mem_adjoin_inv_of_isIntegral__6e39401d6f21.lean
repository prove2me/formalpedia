-- Prove2me | solution 1 for P2M_GlobalTheory_K5_IntFrac_mem_adjoin_inv_of_isIntegral__6e39401d6f21
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:15:18.818467+00:00
-- url     : https://prove2.me/submissions/c3d03898-4e65-472b-8259-0fd69134c49e

import Mathlib
import Definitions.hex_1e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivMemSubalgebraOfValuationLeOneOfUniformizer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.IntFrac
open Polynomial
namespace GlobalTheory.K5.IntFrac
theorem _root_.solution {R K : Type*} [CommRing R] [Field K] [Algebra R K] {z : K}
    (hz : z ≠ 0) (hi : IsIntegral R z) : z ∈ Algebra.adjoin R {z⁻¹} := by
  obtain ⟨p, hpm, hp⟩ := hi
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hpm.coeff_natDegree, map_one,
    one_mul] at hp
  obtain ⟨m, hm⟩ : ∃ m, p.natDegree = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    rw [h, Finset.sum_range_zero, pow_zero, zero_add] at hp
    exact one_ne_zero hp
  rw [hm] at hp
  have hzn : z ^ (m + 1) = -∑ i ∈ Finset.range (m + 1), algebraMap R K (p.coeff i) * z ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hp
  have h1 : z = z ^ (m + 1) * z⁻¹ ^ m := by
    rw [pow_succ, mul_comm (z ^ m) z, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
  have hterm : ∀ i ∈ Finset.range (m + 1), algebraMap R K (p.coeff i) * z ^ i * z⁻¹ ^ m =
      algebraMap R K (p.coeff i) * z⁻¹ ^ (m - i) := by
    intro i hi
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    rw [hk, Nat.add_sub_cancel_left, mul_assoc, pow_add, ← mul_assoc (z ^ i), ← mul_pow,
      mul_inv_cancel₀ hz, one_pow, one_mul]
  have key : z = -∑ i ∈ Finset.range (m + 1), algebraMap R K (p.coeff i) * z⁻¹ ^ (m - i) := by
    rw [← Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← neg_mul, ← hzn]
    exact h1
  have hmem : -∑ i ∈ Finset.range (m + 1), algebraMap R K (p.coeff i) * z⁻¹ ^ (m - i) ∈
      Algebra.adjoin R {z⁻¹} := by
    refine Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _
      (Subalgebra.algebraMap_mem _ _) (Subalgebra.pow_mem _ (Algebra.subset_adjoin ?_) _))
    exact Set.mem_singleton _
  rw [← key] at hmem
  exact hmem
end GlobalTheory.K5.IntFrac
