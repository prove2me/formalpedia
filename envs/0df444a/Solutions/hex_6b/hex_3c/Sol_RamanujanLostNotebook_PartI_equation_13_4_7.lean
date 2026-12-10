-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_13_4_7
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:33:47.210768+00:00
-- url     : https://prove2.me/submissions/b761a398-d40b-46cc-bc66-775d2507f70e

import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_e1.hex_2b.Def_RamanujanLostNotebook_PartI_ch13_ch13Theta
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_13_4_7`

Title: Theta shift identity (13.4.7).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.4, p. 290, eq. (13.4.7).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    ch13Theta (2*m+1) 1 q = (-1 : ℂ)^m * q^(-m*m-m) * ch13Theta 1 1 q := by
  classical
  let f : ℤ → ℂ := fun n => (-1 : ℂ)^n * q^(n*n+n)
  have hpow (a b : ℕ) (hab : a ≤ b) : ‖q‖^b ≤ ‖q‖^a := by
    calc
      ‖q‖^b = ‖q‖^a * ‖q‖^(b-a) := by
        rw [← pow_add, Nat.add_sub_of_le hab]
      _ ≤ ‖q‖^a := mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) a)
        (pow_le_one₀ (norm_nonneg q) hq.le)
  have hf : Summable f := by
    apply Summable.of_nat_of_neg
    · apply (summable_geometric_of_lt_one (norm_nonneg q) hq).of_norm_bounded_eventually_nat
      filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
      have he : (n : ℤ)*(n : ℤ)+(n : ℤ) = ((n*n+n : ℕ) : ℤ) := by push_cast; ring
      change ‖(-1 : ℂ)^(n : ℤ) * q^((n : ℤ)*(n : ℤ)+(n : ℤ))‖ ≤ _
      rw [he]
      simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, zpow_natCast, norm_pow, one_pow, one_mul]
      exact hpow n (n*n+n) (by omega)
    · apply (summable_geometric_of_lt_one (norm_nonneg q) hq).of_norm_bounded_eventually_nat
      filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
      have hh : n ≤ n*n-n := by
        have h := Nat.mul_le_mul_right n hn
        omega
      have he : (-(n : ℤ))*(-(n : ℤ))+(-(n : ℤ)) = ((n*n-n : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega : n ≤ n*n)]
        push_cast
        ring
      change ‖(-1 : ℂ)^(-(n : ℤ)) * q^((-(n : ℤ))*(-(n : ℤ))+(-(n : ℤ)))‖ ≤ _
      rw [he]
      simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, zpow_natCast, norm_pow, one_pow, one_mul]
      exact hpow n (n*n-n) hh
  let e : ℤ ≃ ℤ :=
    { toFun := fun n => -n-1
      invFun := fun n => -n-1
      left_inv := by intro n; change -(-n-1)-1 = n; omega
      right_inv := by intro n; change -(-n-1)-1 = n; omega }
  have hflip (n : ℤ) : f (e n) = -f n := by
    change (-1 : ℂ)^(-n-1) * q^((-n-1)*(-n-1)+(-n-1)) = _
    have he : (-n-1)*(-n-1)+(-n-1) = n*n+n := by ring
    have hs : (-1 : ℂ)^(-n) = (-1 : ℂ)^n := by
      rw [zpow_neg, ← inv_zpow]
      norm_num
    rw [he, sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hs]
    norm_num [f]
    <;> ring
  have hz : (∑' n : ℤ, f n) = 0 := by
    have h := e.tsum_eq f
    have hh : (∑' n : ℤ, f (e n)) = -(∑' n : ℤ, f n) := by
      rw [← tsum_neg]
      exact tsum_congr hflip
    change (∑' n : ℤ, f (e n)) = (∑' n : ℤ, f n) at h
    rw [hh] at h
    linear_combination -h / 2
  let g : ℤ → ℂ := fun n => (n : ℂ) * f n
  let b : ℤ → ℂ := fun n => -(m : ℂ) * f n
  have hb : Summable b := hf.mul_left _
  have hb0 : (∑' n : ℤ, b n) = 0 := by
    change (∑' n : ℤ, (-(m : ℂ)) * f n) = 0
    rw [tsum_mul_left, hz, mul_zero]
  have hadd : (∑' n : ℤ, (g n + b n)) = ∑' n : ℤ, g n := by
    by_cases hg : Summable g
    · rw [hg.tsum_add hb, hb0, add_zero]
    · have hn : ¬ Summable (fun n => g n + b n) := by
        intro h
        apply hg
        exact (h.sub hb).congr (fun n => add_sub_cancel_right (g n) (b n))
      rw [tsum_eq_zero_of_not_summable hn, tsum_eq_zero_of_not_summable hg]
  have hs : (-1 : ℂ)^(-m) = (-1 : ℂ)^m := by
    rw [zpow_neg, ← inv_zpow]
    norm_num
  unfold ch13Theta
  simp only [ch13Falling, Finset.prod_range_succ, Finset.prod_range_zero,
    Int.ofNat_zero, sub_zero, one_mul]
  calc
    _ = ∑' n : ℤ, (-1 : ℂ)^(n + -m) * ((n + -m : ℤ) : ℂ) *
        q^((n + -m)*(n + -m)+(2*m+1)*(n + -m)) := by
      exact ((Equiv.addRight (-m)).tsum_eq _).symm
    _ = (-1 : ℂ)^m * q^(-m*m-m) * (∑' n : ℤ, (g n + b n)) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      have he : (n + -m)*(n + -m)+(2*m+1)*(n + -m) =
          (-m*m-m)+(n*n+n) := by ring
      rw [he, zpow_add₀ hq0, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hs]
      push_cast
      dsimp [g,b,f]
      ring
    _ = _ := by
      rw [hadd]
      congr 1
      apply tsum_congr
      intro n
      dsimp [g,f]
      ring
