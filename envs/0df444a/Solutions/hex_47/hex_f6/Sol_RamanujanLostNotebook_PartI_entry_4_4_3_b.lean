-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_4_3_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:14:31.903467+00:00
-- url     : https://prove2.me/submissions/3a59c814-18bd-40ea-8b6f-4151b8c86b79

import Definitions.hex_1a.hex_48.Def_RamanujanLostNotebook_PartI_ch04_ch04C
import Definitions.hex_b4.hex_d2.Def_RamanujanLostNotebook_PartI_ch04_ch04LambertTerm
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_4_3_b`

Title: C to power 2 as a Lambert quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.4.3, p. 120, eq. (4.4.18).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable (ch04LambertTerm 5 1 1 q) ∧
    Summable (ch04LambertTerm 5 3 1 q) ∧
    (∑' n : ℤ, ch04LambertTerm 5 3 1 q n) ≠ 0 ∧ ch04C q ^ 2 = (∑' n : ℤ, ch04LambertTerm 5 1 1 q n) / (∑' n : ℤ, ch04LambertTerm 5 3 1 q n) := by
  let P (k : ℕ) := RNotes.qPochhammerInfinity (q ^ k) (q ^ 5)
  have hp (k : ℕ) (hk : 0 < k) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hP (k : ℕ) (hk : 0 < k) : P k ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (hp k hk) (hp 5 (by decide))
  have h1 : q ≠ 1 := by
    rintro rfl
    simpa using hq
  have hd : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h51 : q ^ 5 / q = q ^ 4 := by field_simp [hq0] <;> ring
  have h53 : q ^ 5 / q ^ 3 = q ^ 2 := by field_simp [hq0] <;> ring
  have h6 : q * q ^ 5 = q ^ 6 := by ring
  have hs : P 1 = (1 - q) * P 6 := by
    have ht : RNotes.qPochhammerInfinity q (q ^ 5) =
        (1 - q) * RNotes.qPochhammerInfinity (q * q ^ 5) (q ^ 5) := by
      simpa [RNotes.Upstream.finiteQPoch] using
        RNotes.qPochhammerInfinity_eq_finite_mul_shift q (q ^ 5) (hp 5 (by decide)) 1
    rw [h6] at ht
    simpa only [P, pow_one] using ht
  have hP1 : RNotes.qPochhammerInfinity q (q ^ 5) = P 1 := by
    simp [P]
  have hK1 := RNotes.PartIII.Chapter04.Entry_4_2_2.kronecker_hasSum
    q (q ^ 5) q hq0 (pow_ne_zero _ hq0) (hp 5 (by decide))
    (by rw [h6]; exact hp 6 (by decide)) (by rw [h51]; exact hp 4 (by decide))
    hq0 hq (by rw [h51]; exact hp 4 (by decide)) h1
  have hK3 := RNotes.PartIII.Chapter04.Entry_4_2_2.kronecker_hasSum
    q (q ^ 5) (q ^ 3) hq0 (pow_ne_zero _ hq0) (hp 5 (by decide))
    (by rw [h6]; exact hp 6 (by decide)) (by rw [h51]; exact hp 4 (by decide))
    (pow_ne_zero _ hq0) (hp 3 (by decide)) (by rw [h53]; exact hp 2 (by decide)) h1
  have hv1 : RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
      q (q * q ^ 5) (q ^ 5) q =
      (1 - q) * (P 5 ^ 2 * P 2 * P 3 / (P 1 * P 4) ^ 2) := by
    unfold RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
    rw [show q * q ^ 5 / q = q ^ 5 by field_simp [hq0],
      show q ^ 5 / (q * q) = q ^ 3 by field_simp [hq0] <;> ring,
      show q * q ^ 5 / (q * q) = q ^ 4 by field_simp [hq0] <;> ring,
      h51, show q * q = q ^ 2 by ring, h6, hP1]
    change P 5 * P 5 * P 2 * P 3 / (P 6 * P 4 * P 1 * P 4) = _
    rw [hs]
    field_simp [hd, hP 6 (by decide), hP 4 (by decide)] <;> ring
  have hv3 : RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
      q (q * q ^ 5) (q ^ 5) (q ^ 3) =
      (1 - q) * (P 5 ^ 2 / (P 2 * P 3)) := by
    unfold RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
    rw [show q * q ^ 5 / q = q ^ 5 by field_simp [hq0],
      show q ^ 5 / (q * q ^ 3) = q by field_simp [hq0] <;> ring,
      show q * q ^ 5 / (q * q ^ 3) = q ^ 2 by field_simp [hq0] <;> ring,
      h51, show q * q ^ 3 = q ^ 4 by ring, h6, hP1]
    change P 5 * P 5 * P 4 * P 1 / (P 6 * P 4 * P 3 * P 2) = _
    rw [hs]
    field_simp [hd, hP 6 (by decide), hP 4 (by decide), hP 2 (by decide), hP 3 (by decide)] <;> ring
  rw [hv1] at hK1
  rw [hv3] at hK3
  have hc (w : ℂ) : (1 - q)⁻¹ * ((1 - q) * w) = w := by
    rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  have htransfer (k : ℕ) (v : ℂ)
      (hh : HasSum (fun n : ℤ => (1 - q) / (1 - q * (q ^ 5) ^ n) * (q ^ k) ^ n)
        ((1 - q) * v)) : HasSum (ch04LambertTerm 5 k 1 q) v := by
    have h := hh.mul_left (1 - q)⁻¹
    rw [hc] at h
    apply h.congr_fun
    intro n
    unfold ch04LambertTerm
    have hn (j : ℕ) : q ^ ((j : ℤ) * n) = (q ^ j) ^ n := by
      rw [zpow_mul, zpow_natCast]
    rw [zpow_add₀ hq0, hn 5, hn k]
    simp only [Nat.cast_one, zpow_one]
    rw [mul_comm ((q ^ 5) ^ n) q]
    simp only [div_eq_mul_inv]
    calc
      _ = ((1 - q)⁻¹ * (1 - q)) * ((q ^ k) ^ n * (1 - q * (q ^ 5) ^ n)⁻¹) := by
        rw [inv_mul_cancel₀ hd, one_mul]
      _ = _ := by ac_rfl
  have hA := htransfer 1 _ (by simpa only [pow_one] using hK1)
  have hB := htransfer 3 _ hK3
  have hB0 : P 5 ^ 2 / (P 2 * P 3) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (hP 5 (by decide)))
      (mul_ne_zero (hP 2 (by decide)) (hP 3 (by decide)))
  refine ⟨hA.summable, hB.summable, ?_, ?_⟩
  · rw [hB.tsum_eq]
    exact hB0
  rw [hA.tsum_eq, hB.tsum_eq]
  have hC : ch04C q = P 2 * P 3 / (P 1 * P 4) := by
    unfold ch04C
    change P 2 * P 3 / (RNotes.qPochhammerInfinity q (q ^ 5) * P 4) = _
    rw [hP1]
  rw [hC]
  field_simp [hP 1 (by decide), hP 2 (by decide), hP 3 (by decide),
    hP 4 (by decide), hP 5 (by decide)] <;> ring
