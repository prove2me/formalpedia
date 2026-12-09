-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_13_4_8
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-08T22:41:51.946362+00:00
-- url     : https://prove2.me/submissions/0abf8e12-2f18-4c8b-a682-e7e664383be1

import Mathlib
import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_e1.hex_2b.Def_RamanujanLostNotebook_PartI_ch13_ch13Theta
import Definitions.hex_08.hex_30.Def_RNotes_P2M_PartI_equation_13_4_8_aux

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_13_4_8`

Title: Theta shift identity (13.4.8).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.4, p. 290, eq. (13.4.8).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open scoped BigOperators

noncomputable section

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
theorem solution (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    ch13Theta (2*m) 2 q = (-1 : ℂ)^m * q^(-m*m+1) * deriv (ch13Theta 0 0) q +
      (-1 : ℂ)^m * (m : ℂ) * ((m+1 : ℤ) : ℂ) * q^(-m*m) * ch13Theta 0 0 q := by
  classical
  let D : ℂ := ∑' n : ℤ, (-1 : ℂ)^n * (n : ℂ)^2 * q^(n*n-1)
  let V : ℂ := ch13Theta (2*m) 2 q
  have hTderiv : HasDerivAt (fun z : ℂ => ch13Theta 0 0 z) D q := by
    simpa [D] using theta13_zero_hasDeriv q hq0 hq
  have hD : deriv (ch13Theta 0 0) q = D := hTderiv.deriv
  have hT : ch13Theta 0 0 q = ∑' n : ℤ, (-1 : ℂ)^n * q^(n*n) := by
    simp [ch13Theta, ch13Falling, Finset.range_zero]
  -- The reindexed left-hand series.
  let b : ℤ → ℂ := fun n => (-1 : ℂ)^(n-m) *
    (((n-m : ℤ) : ℂ) * ((n-m-1 : ℤ) : ℂ)) * q^(n*n-m*m)
  -- The right-hand series after differentiating and expanding.
  let a : ℤ → ℂ := fun n => (-1 : ℂ)^(m+n) *
    ((n : ℂ)^2 + (m : ℂ) * ((m+1 : ℤ) : ℂ)) * q^(n*n-m*m)
  -- The odd difference series.
  let d : ℤ → ℂ := fun n => (-1 : ℂ)^(m+n) *
    ((2*m+1 : ℤ) : ℂ) * (n : ℂ) * q^(n*n-m*m)
  have hV_eq : V = ∑' n : ℤ, b n := by
    unfold V ch13Theta
    simp only [ch13Falling, Finset.prod_range_succ, Finset.range_one,
      Finset.prod_singleton, Nat.cast_zero, sub_zero]
    calc
      (∑' k : ℤ, (-1 : ℂ)^k *
          ((k : ℂ) * ((k-1 : ℤ) : ℂ)) * q^(k*k+2*m*k))
          = ∑' n : ℤ, (-1 : ℂ)^(n-m) *
              (((n-m : ℤ) : ℂ) * ((n-m-1 : ℤ) : ℂ)) *
                q^((n-m)*(n-m)+2*m*(n-m)) :=
            ((Equiv.addRight (-m)).tsum_eq _).symm
      _ = ∑' n : ℤ, b n := by
        apply tsum_congr
        intro n
        dsimp [b]
        rw [show (n-m)*(n-m)+2*m*(n-m) = n*n-m*m by ring]
  have hinner1 : Summable (fun n : ℤ =>
      (-1 : ℂ)^n * (n : ℂ)^2 * q^(n*n-1)) := by
    have h := (theta13_poly_summable q hq0 hq 1 0 0).mul_left (q⁻¹)
    refine h.congr ?_
    intro n
    simp only [one_mul, zero_mul, add_zero]
    rw [show q⁻¹ * ((-1 : ℂ)^n * (n : ℂ)^2 * q^(n*n))
        = ((-1 : ℂ)^n * (n : ℂ)^2) * (q^(n*n) * q^(-1 : ℤ)) by
          rw [zpow_neg_one]
          ring]
    rw [← zpow_add₀ hq0]
    congr 1
  have hinner2 : Summable (fun n : ℤ => (-1 : ℂ)^n * q^(n*n)) := by
    simpa using (theta13_poly_summable q hq0 hq 0 0 1)
  have hRHS : (-1 : ℂ)^m * q^(-m*m+1) * deriv (ch13Theta 0 0) q +
      (-1 : ℂ)^m * (m : ℂ) * ((m+1 : ℤ) : ℂ) * q^(-m*m) * ch13Theta 0 0 q
      = ∑' n : ℤ, a n := by
    rw [hD, hT]
    rw [← tsum_mul_left, ← tsum_mul_left]
    have hA1 := hinner1.mul_left ((-1 : ℂ)^m * q^(-m*m+1))
    have hA2 := hinner2.mul_left
      ((-1 : ℂ)^m * (m : ℂ) * ((m+1 : ℤ) : ℂ) * q^(-m*m))
    rw [← Summable.tsum_add hA1 hA2]
    apply tsum_congr
    intro n
    dsimp [a]
    have h1 : q^(-m*m+1) * q^(n*n-1) = q^(n*n-m*m) := by
      rw [← zpow_add₀ hq0]
      congr 1
      ring
    have h2 : q^(-m*m) * q^(n*n) = q^(n*n-m*m) := by
      rw [← zpow_add₀ hq0]
      congr 1
      ring
    have hs : (-1 : ℂ)^m * (-1 : ℂ)^n = (-1 : ℂ)^(m+n) := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    rw [show ((-1 : ℂ)^m * q^(-m*m+1)) *
          ((-1 : ℂ)^n * (n : ℂ)^2 * q^(n*n-1))
        = ((-1 : ℂ)^m * (-1 : ℂ)^n) * (n : ℂ)^2 *
            (q^(-m*m+1) * q^(n*n-1)) by ring]
    rw [h1]
    rw [show ((-1 : ℂ)^m * (m : ℂ) * ((m+1 : ℤ) : ℂ) * q^(-m*m)) *
          ((-1 : ℂ)^n * q^(n*n))
        = ((-1 : ℂ)^m * (-1 : ℂ)^n) *
            ((m : ℂ) * ((m+1 : ℤ) : ℂ)) *
            (q^(-m*m) * q^(n*n)) by ring]
    rw [h2, hs]
    ring
  have hb : Summable b := by
    have h := (theta13_summable_zpow q hq0 hq (2*m) 2).comp_injective
      (Equiv.addRight (-m)).injective
    refine h.congr ?_
    intro n
    dsimp [b]
    simp only [ch13Falling, Finset.prod_range_succ, Finset.range_one,
      Finset.prod_singleton, Nat.cast_zero, sub_zero]
    rw [show (n + -m)*(n + -m)+2*m*(n + -m) = n*n-m*m by ring]
    ring
  have hd : Summable d := by
    have h := (theta13_summable_zpow q hq0 hq 0 1).mul_left
      ((-1 : ℂ)^m * ((2*m+1 : ℤ) : ℂ) * q^(-m*m))
    refine h.congr ?_
    intro n
    dsimp [d]
    simp only [ch13Falling, Finset.prod_range_succ, Finset.range_one,
      Finset.prod_singleton, Nat.cast_zero, sub_zero, mul_zero, zero_mul,
      add_zero]
    have hs : (-1 : ℂ)^m * (-1 : ℂ)^n = (-1 : ℂ)^(m+n) := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    rw [show ((-1 : ℂ)^m * ((2*m+1 : ℤ) : ℂ) * q^(-m*m)) *
          ((-1 : ℂ)^n * (n : ℂ) * q^(n*n))
        = ((-1 : ℂ)^m * (-1 : ℂ)^n) * ((2*m+1 : ℤ) : ℂ) * (n : ℂ) *
            (q^(-m*m) * q^(n*n)) by ring]
    rw [← zpow_add₀ hq0]
    rw [show -m*m + n*n = n*n - m*m by ring]
    rw [hs]
  have hd_anti : ∀ n : ℤ, d (-n) = -d n := by
    intro n
    dsimp [d]
    rw [show (-n)*(-n)-m*m = n*n-m*m by ring]
    have hs : (-1 : ℂ)^(m + -n) = (-1 : ℂ)^(m+n) := by
      rw [show m + -n = (m+n) + -2*n by ring]
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      have : (-1 : ℂ)^(-2*n) = 1 := by
        rw [show (-2*n : ℤ) = -(2*n) by ring, zpow_neg]
        rw [show ((-1 : ℂ)^(2*n)) = 1 by
          rw [← Int.cast_negOnePow]
          simp [Int.negOnePow_two_mul]]
        simp
      rw [this, mul_one]
    rw [hs]
    push_cast
    ring
  have hzero : (∑' n : ℤ, d n) = 0 := by
    have h : (∑' n : ℤ, d n) = -(∑' n : ℤ, d n) := by
      calc
        (∑' n : ℤ, d n) = ∑' n : ℤ, d (-n) := ((Equiv.neg ℤ).tsum_eq d).symm
        _ = ∑' n : ℤ, (-d n) := tsum_congr hd_anti
        _ = _ := tsum_neg
    linear_combination h / 2
  have hba : (∑' n : ℤ, b n) = ∑' n : ℤ, a n := by
    have hpoint : ∀ n : ℤ, a n = b n + d n := by
      intro n
      have hs : (-1 : ℂ)^(n-m) = (-1 : ℂ)^(m+n) := by
        rw [show n - m = (m+n) + (-2*m) by ring]
        rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
        have h2 : (-1 : ℂ)^(-2*m) = 1 := by
          rw [show (-2*m : ℤ) = -(2*m) by ring, zpow_neg]
          rw [show ((-1 : ℂ)^(2*m)) = 1 by
            rw [← Int.cast_negOnePow]
            simp [Int.negOnePow_two_mul]]
          simp
        rw [h2, mul_one]
      dsimp [a, b, d]
      push_cast
      rw [hs]
      ring
    have ha : Summable a := (hb.add hd).congr (fun n => (hpoint n).symm)
    calc
      (∑' n : ℤ, b n) = ∑' k : ℤ, (a k - d k) := by
        apply tsum_congr
        intro k
        have := hpoint k
        rw [this]
        ring
      _ = (∑' n : ℤ, a n) - (∑' n : ℤ, d n) := by
        rw [Summable.tsum_sub ha hd]
      _ = ∑' n : ℤ, a n := by rw [hzero, sub_zero]
  change V = (-1 : ℂ)^m * q^(-m*m+1) * deriv (ch13Theta 0 0) q +
    (-1 : ℂ)^m * (m : ℂ) * ((m+1 : ℤ) : ℂ) * q^(-m*m) * ch13Theta 0 0 q
  rw [hV_eq, hba, ← hRHS]
