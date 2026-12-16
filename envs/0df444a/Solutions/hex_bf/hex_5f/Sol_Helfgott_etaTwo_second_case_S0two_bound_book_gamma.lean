-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_S0two_bound_book_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T00:39:50.016108+00:00
-- url     : https://prove2.me/submissions/e023a453-fc70-4661-8594-c9c8f4a4f5d8

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_ac.hex_5c.Def_Helfgott_MinorArcZeroSums

open Finset
open ArithmeticFunction (vonMangoldt)

namespace Helfgott

/-- Only the prime powers `v = p^α`, `j ≤ α`, contribute to `∑_{v ≤ N, p^j | v} Λ(v) g(v)`. -/
theorem sum_vonMangoldt_pow_dvd_le {p j N : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (g : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) :
    ∑ v ∈ Finset.Icc 1 N with p ^ j ∣ v, (vonMangoldt v : ℝ) * g v ≤
      Real.log p * ∑ α ∈ Finset.Icc j (Nat.log p N), g (p ^ α) := by
  rw [← sum_filter_ne_zero]
  have hsub : {v ∈ {v ∈ Finset.Icc 1 N | p ^ j ∣ v} | (vonMangoldt v : ℝ) * g v ≠ 0} ⊆
      (Finset.Icc j (Nat.log p N)).image (p ^ ·) := by
    intro v hv
    simp only [mem_filter, Finset.mem_Icc] at hv
    obtain ⟨⟨⟨hv1, hvN⟩, hdv⟩, hne⟩ := hv
    have hΛ : (vonMangoldt v : ℝ) ≠ 0 := left_ne_zero_of_mul hne
    obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff _).1
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
    have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).1
      (hp.dvd_of_dvd_pow ((dvd_pow_self p (by omega)).trans hdv))
    subst hpr
    refine mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨(Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 hdv,
      Nat.le_log_of_pow_le hp.one_lt hvN⟩, rfl⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun v _ _ =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hg v)).trans (le_of_eq ?_)
  rw [sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h), mul_sum]
  refine sum_congr rfl fun α hα => ?_
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by have := (Finset.mem_Icc.1 hα).1; omega),
    ArithmeticFunction.vonMangoldt_apply_prime hp]

end Helfgott


open Helfgott

set_option maxHeartbeats 400000 in
theorem solution (α : AddCircle (1 : ℝ)) (x : ℝ) (hx : 1 ≤ x) :
    ‖S0two α x‖ ≤ 3 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have heta : ∀ t : ℝ, etaTwo t ≤ 3 := by
    intro t
    simp only [etaTwo]
    split_ifs with ht
    · have hmax : max (Real.log 2 - |Real.log (2 * t)|) 0 ≤ Real.log 2 :=
        max_le (by linarith [abs_nonneg (Real.log (2 * t))]) (Real.log_pos (by norm_num)).le
      nlinarith [hmax, Real.log_two_lt_d9]
    · norm_num
  have heta0 : ∀ t : ℝ, 0 ≤ etaTwo t := by
    intro t
    simp only [etaTwo]
    split_ifs with ht
    · exact mul_nonneg (by norm_num) (le_max_right _ _)
    · norm_num
  have hfour : ∀ (m : ℤ), ‖fourier m α‖ = 1 := fun m => by
    rw [fourier_apply]
    simpa using Circle.norm_coe (AddCircle.toCircle (m • α))
  have hwt : ∀ n : ℕ, ‖wt α x n‖ ≤ 3 := by
    intro n
    rw [wt, norm_mul, hfour (n : ℤ), one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (heta0 _)]
    exact heta _
  have h1 : ‖S0two α x‖ ≤
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with 2 ∣ n, (ArithmeticFunction.vonMangoldt n : ℝ) * 3 := by
    simp only [S0two]
    refine (norm_sum_le _ _).trans ?_
    rw [sum_filter]
    refine sum_le_sum fun n _ => ?_
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    by_cases ho : Odd n
    · have hnot : ¬ 2 ∣ n := by
        rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.2 ho
      simp [ho, hnot]
    · have htwo : 2 ∣ n := by
        rw [← even_iff_two_dvd]; exact Nat.not_odd_iff_even.1 ho
      rw [if_neg ho, if_pos htwo, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hΛ]
      exact mul_le_mul_of_nonneg_left (hwt n) hΛ
  have h2 := sum_vonMangoldt_pow_dvd_le Nat.prime_two le_rfl (fun _ => (3 : ℝ))
    (fun _ => by norm_num) (N := ⌊x⌋₊)
  have h3 : Real.log 2 * ∑ _a ∈ Finset.Icc 1 (Nat.log 2 ⌊x⌋₊), (3 : ℝ) ≤ 3 * Real.log x := by
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    have hK : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ x :=
      (Nat.cast_le.2 (Nat.pow_log_le_self 2 (by have h : 0 < ⌊x⌋₊ := Nat.floor_pos.2 hx; omega))).trans (Nat.floor_le hx0.le)
    have := Real.log_le_log (by positivity) hK
    push_cast at this
    rw [Real.log_pow] at this
    nlinarith
  simp only [pow_one, Nat.cast_ofNat] at h2
  linarith
