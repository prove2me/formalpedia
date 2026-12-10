-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_13_4_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:33:44.813765+00:00
-- url     : https://prove2.me/submissions/3019b523-b60e-4c9b-8252-3f828601d4e0

import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_e1.hex_2b.Def_RamanujanLostNotebook_PartI_ch13_ch13Theta
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_13_4_6`

Title: Theta shift identity (13.4.6).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.4, p. 289, eq. (13.4.6).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    ch13Theta (2*m) 1 q = (-1 : ℂ)^(m-1) * q^(-m*m) * (m : ℂ) * ch13Theta 0 0 q := by
  classical
  have hs (n : ℤ) : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
    calc
      (-1 : ℂ) ^ (-n) = ((-1 : ℂ)⁻¹) ^ n := by rw [inv_zpow, zpow_neg]
      _ = _ := by norm_num
  let f : ℤ → ℂ := fun n => (-1 : ℂ)^n * q^(n*n)
  let g : ℤ → ℂ := fun n => (n : ℂ) * f n
  have hfneg (n : ℤ) : f (-n) = f n := by
    dsimp [f]
    rw [hs, show (-n)*(-n) = n*n by ring]
  have hgneg (n : ℤ) : g (-n) = -g n := by
    simp only [g, Int.cast_neg, hfneg, neg_mul]
  have hnormf (n : ℕ) : ‖f (n : ℤ)‖ = ‖q‖^(n*n) := by
    change ‖(-1 : ℂ)^(n : ℤ) * q^((n : ℤ)*(n : ℤ))‖ = _
    rw [← Int.natCast_mul, zpow_natCast, zpow_natCast]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hnormg (n : ℕ) : ‖g (n : ℤ)‖ = (n : ℝ) * ‖q‖^(n*n) := by
    change ‖((n : ℤ) : ℂ) * f (n : ℤ)‖ = _
    rw [norm_mul, hnormf]
    simp
  have hfn : Summable (fun n : ℕ => f (n : ℤ)) := by
    apply Summable.of_norm_bounded
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
    intro n
    have hn : n ≤ n*n := by
      cases n <;> nlinarith
    have hp : ‖q‖^(n*n) ≤ ‖q‖^n := by
      rw [← Nat.add_sub_of_le hn, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) n)
        (pow_le_one₀ (norm_nonneg q) hq.le)
    rw [hnormf]
    exact hp
  have hgn : Summable (fun n : ℕ => g (n : ℤ)) := by
    apply Summable.of_norm_bounded
      (summable_norm_pow_mul_geometric_of_norm_lt_one 1 hq)
    intro n
    have hn : n ≤ n*n := by
      cases n <;> nlinarith
    have hp : ‖q‖^(n*n) ≤ ‖q‖^n := by
      rw [← Nat.add_sub_of_le hn, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) n)
        (pow_le_one₀ (norm_nonneg q) hq.le)
    have hb := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) n)
    rw [hnormg]
    simpa using hb
  have hf : Summable f := summable_int_iff_summable_nat_and_neg.mpr
    ⟨hfn, by simpa only [hfneg] using hfn⟩
  have hg : Summable g := summable_int_iff_summable_nat_and_neg.mpr
    ⟨hgn, by simpa only [hgneg] using hgn.neg⟩
  have hz : (∑' n : ℤ, g n) = 0 := by
    have h : (∑' n : ℤ, g n) = -(∑' n : ℤ, g n) := by
      calc
        (∑' n : ℤ, g n) = ∑' n : ℤ, g (-n) := ((Equiv.neg ℤ).tsum_eq g).symm
        _ = ∑' n : ℤ, (-g n) := tsum_congr hgneg
        _ = _ := tsum_neg
    linear_combination h / 2
  have hsign : (-1 : ℂ)^(m-1) = -((-1 : ℂ)^m) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    norm_num
    <;> ring
  unfold ch13Theta
  simp only [ch13Falling, Finset.range_one, Finset.prod_singleton,
    Nat.cast_zero, sub_zero, Finset.range_zero, Finset.prod_empty, mul_one,
    zero_mul, add_zero]
  change (∑' n : ℤ, (-1 : ℂ)^n * (n : ℂ) * q^(n*n+2*m*n)) =
    (-1 : ℂ)^(m-1) * q^(-m*m) * (m : ℂ) * (∑' n : ℤ, f n)
  calc
    _ = ∑' n : ℤ, (-1 : ℂ)^(n + -m) * ((n + -m : ℤ) : ℂ) *
        q^((n + -m)*(n + -m)+2*m*(n + -m)) :=
      ((Equiv.addRight (-m)).tsum_eq _).symm
    _ = ∑' n : ℤ, ((-1 : ℂ)^m * q^(-m*m) *
        (g n - (m : ℂ) * f n)) := by
      apply tsum_congr
      intro n
      have he : (n + -m)*(n + -m)+2*m*(n + -m) = -m*m+n*n := by ring
      rw [he, zpow_add₀ hq0, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hs]
      simp only [g, f, Int.cast_add, Int.cast_neg]
      ring
    _ = _ := by
      rw [tsum_mul_left, hg.tsum_sub (hf.mul_left (m : ℂ)), tsum_mul_left, hz, hsign]
      ring
