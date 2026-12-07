-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_4_3_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:14:44.879133+00:00
-- url     : https://prove2.me/submissions/bf454330-d516-4371-87e3-4eea29409fcf

import Definitions.hex_1a.hex_48.Def_RamanujanLostNotebook_PartI_ch04_ch04C
import Definitions.hex_b4.hex_d2.Def_RamanujanLostNotebook_PartI_ch04_ch04LambertTerm
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_4_3_c`

Title: C to power 2 as a Lambert quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.4.3, p. 120, eq. (4.4.19).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable (ch04LambertTerm 5 1 2 q) ∧
    Summable (ch04LambertTerm 5 2 2 q) ∧
    (∑' n : ℤ, ch04LambertTerm 5 2 2 q n) ≠ 0 ∧ ch04C q ^ 2 = (∑' n : ℤ, ch04LambertTerm 5 1 2 q n) / (∑' n : ℤ, ch04LambertTerm 5 2 2 q n) := by
  let P (k : ℕ) := RNotes.qPochhammerInfinity (q ^ k) (q ^ 5)
  have hp (k : ℕ) (hk : 0 < k) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hP (k : ℕ) (hk : 0 < k) : P k ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (hp k hk) (hp 5 (by decide))
  have aux (i j : ℕ) (hi : 0 < i) (hj : 0 < j)
      (hi5 : i < 5) (hj5 : j < 5) (hij : i + j < 5) :
      HasSum (ch04LambertTerm 5 i j q)
        (P 5 * P 5 * P (j+i) * P (5-j-i) /
          (P j * P (5-j) * P i * P (5-i))) := by
    have ha : q ^ j ≠ 1 := by
      intro h
      have hh := hp j hj
      rw [h, norm_one] at hh
      exact (lt_irrefl 1) hh
    have hd : 1 - q ^ j ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
    have hdiv (a b : ℕ) (hab : b ≤ a) :
        q ^ a / q ^ b = q ^ (a-b) := by
      apply (div_eq_iff (pow_ne_zero _ hq0)).2
      rw [← pow_add]
      congr 1
      omega
    have hK := RNotes.PartIII.Chapter04.Entry_4_2_2.kronecker_hasSum
      (q ^ j) (q ^ 5) (q ^ i) (pow_ne_zero _ hq0) (pow_ne_zero _ hq0)
      (hp 5 (by decide))
      (by rw [← pow_add]; exact hp (j+5) (by omega))
      (by rw [hdiv 5 j (by omega)]; exact hp (5-j) (by omega))
      (pow_ne_zero _ hq0) (hp i hi)
      (by rw [hdiv 5 i (by omega)]; exact hp (5-i) (by omega)) ha
    have hs : P j = (1 - q ^ j) * P (j+5) := by
      simpa [P, RNotes.Upstream.finiteQPoch, ← pow_add] using
        RNotes.qPochhammerInfinity_eq_finite_mul_shift (q ^ j) (q ^ 5)
          (hp 5 (by decide)) 1
    have hv : RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
        (q ^ j) (q ^ j * q ^ 5) (q ^ 5) (q ^ i) =
        (1 - q ^ j) * (P 5 * P 5 * P (j+i) * P (5-j-i) /
          (P j * P (5-j) * P i * P (5-i))) := by
      unfold RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
      rw [show q ^ j * q ^ 5 / q ^ j = q ^ 5 by
        field_simp [hq0], ← pow_add, ← pow_add,
        hdiv 5 (j+i) (by omega), hdiv (j+5) (j+i) (by omega),
        hdiv 5 j (by omega)]
      have he : j+5-(j+i) = 5-i := by omega
      have hf : 5-(j+i) = 5-j-i := by omega
      rw [he, hf]
      change P 5 * P 5 * P (j+i) * P (5-j-i) /
        (P (j+5) * P (5-j) * P i * P (5-i)) = _
      rw [hs]
      field_simp [hd, hP (j+5) (by omega), hP (5-j) (by omega),
        hP i hi, hP (5-i) (by omega)] <;> ring
    rw [hv] at hK
    have h := hK.mul_left (1 - q ^ j)⁻¹
    rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul] at h
    apply h.congr_fun
    intro n
    unfold ch04LambertTerm
    have hn (k : ℕ) : q ^ ((k : ℤ) * n) = (q ^ k) ^ n := by
      rw [zpow_mul, zpow_natCast]
    rw [zpow_add₀ hq0, hn 5, hn i, zpow_natCast]
    rw [mul_comm ((q ^ 5) ^ n) (q ^ j)]
    simp only [div_eq_mul_inv]
    calc
      _ = ((1 - q ^ j)⁻¹ * (1 - q ^ j)) *
          ((q ^ i) ^ n * (1 - q ^ j * (q ^ 5) ^ n)⁻¹) := by
        rw [inv_mul_cancel₀ hd, one_mul]
      _ = _ := by ring
  have hA := aux 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hB := aux 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have p1 := hP 1 (by decide)
  have p2 := hP 2 (by decide)
  have p3 := hP 3 (by decide)
  have p4 := hP 4 (by decide)
  have p5 := hP 5 (by decide)
  have hA' : HasSum (ch04LambertTerm 5 1 2 q)
      (P 5 * P 5 / (P 1 * P 4)) := by
    convert hA using 1
    change P 5 * P 5 / (P 1 * P 4) =
      P 5 * P 5 * P 3 * P 2 / (P 2 * P 3 * P 1 * P 4)
    field_simp [p1, p2, p3, p4] <;> ring
  have hB' : HasSum (ch04LambertTerm 5 2 2 q)
      (P 5 * P 5 * P 4 * P 1 / (P 2 * P 3 * P 2 * P 3)) := hB
  refine ⟨hA'.summable, hB'.summable, ?_, ?_⟩
  · rw [hB'.tsum_eq]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero p5 p5) p4) p1)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero p2 p3) p2) p3)
  · rw [hA'.tsum_eq, hB'.tsum_eq]
    unfold ch04C
    have hqP : qPochInf q (q ^ 5) = P 1 := by
      simp only [P, pow_one, qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
    rw [hqP]
    change (P 2 * P 3 / (P 1 * P 4)) ^ 2 =
      (P 5 * P 5 / (P 1 * P 4)) /
        (P 5 * P 5 * P 4 * P 1 / (P 2 * P 3 * P 2 * P 3))
    field_simp [p1, p2, p3, p4, p5] <;> ring
