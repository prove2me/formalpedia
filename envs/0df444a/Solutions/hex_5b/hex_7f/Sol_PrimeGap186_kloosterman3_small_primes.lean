-- Prove2me | solution 1 for PrimeGap186.kloosterman3_small_primes
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T10:17:27.722529+00:00
-- url     : https://prove2.me/submissions/4f13c481-34e0-4fe4-8a42-f061999e73e1

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_65.hex_09.Thm_PrimeGap186_kloosterman3_second_moment
namespace PrimeGap186
private theorem neg_symm (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    normalizedKloosterman3 p (-c) = (starRingEnd ℂ) (normalizedKloosterman3 p c) := by
  unfold normalizedKloosterman3
  rw [map_mul, map_inv₀, map_natCast]
  congr 1
  simp_rw [map_sum]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ ?_
  intro u
  refine Fintype.sum_equiv (Equiv.neg _) _ _ ?_
  intro v
  refine Fintype.sum_equiv (Equiv.neg _) _ _ ?_
  intro w
  simp only [Equiv.neg_apply, neg_mul, mul_neg, neg_neg, ← neg_add,
    apply_ite (starRingEnd ℂ), map_zero, AddChar.map_neg_eq_conj]
  by_cases h : u * v * w = -c
  · simp [h]
  · have h' : -(u * v * w) ≠ c := fun he => h (neg_eq_iff_eq_neg.mp he)
    simp [h, h']

end PrimeGap186
open PrimeGap186
theorem solution (p : ℕ) [Fact p.Prime] (c : ZMod p)
    (hc : c ≠ 0) (hp : p ≤ 19) : ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ) := by
  let f (x : ZMod p) := ‖normalizedKloosterman3 p x‖ ^ 2
  have ppos : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have e : ∑ x, f x < (p : ℝ) - 1 := by
    apply lt_of_mul_lt_mul_left _ ppos.le
    dsimp only [f]
    rw [kloosterman3_second_moment]
    linarith
  by_cases h : p = 2
  · have h1 : f c ≤ ∑ x, f x := Finset.single_le_sum (f := f)
      (fun x _ => sq_nonneg _) (Finset.mem_univ c)
    have h2 : (p : ℝ) = 2 := by exact_mod_cast h
    dsimp only [f] at h1 e
    nlinarith
  have ne : c ≠ -c := by
    intro he
    have hh : (2 : ZMod p) * c = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he
    have htwo : (2 : ZMod p) ≠ 0 := by
      have hlt : 2 < p := by have := (Fact.out : Nat.Prime p).two_le; omega
      exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 from by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by decide) hlt)
    exact (mul_ne_zero htwo hc) hh
  have hpair : ∑ x ∈ ({c, -c} : Finset (ZMod p)), f x ≤ ∑ x, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_pair ne] at hpair
  have hsame : f (-c) = f c := by simp [f, neg_symm]
  rw [hsame] at hpair
  have h19 : (p : ℝ) ≤ 19 := by exact_mod_cast hp
  have h9 : f c ≤ 9 := by linarith
  dsimp only [f] at h9
  nlinarith
