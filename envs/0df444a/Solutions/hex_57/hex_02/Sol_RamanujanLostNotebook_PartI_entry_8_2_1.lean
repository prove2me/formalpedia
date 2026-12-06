-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_8_2_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:01:41.631893+00:00
-- url     : https://prove2.me/submissions/dfc99cf7-1410-4c24-8409-8e35eec702a1

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_7c.hex_d4.Def_RNotes_PartI_Chapter08_Entry_8_2_1
import Definitions.hex_28.hex_a7.Def_RNotes_PartI_Chapter08_Entry_8_2_1_Proof
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_8_2_1`

Title: Cubic-root q-series product.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Entry 8.2.1, p. 203, eq. (8.2.10).
Follows from: `RNotes.PartI.Chapter08.Entry_8_2_1_Proof.entry_8_2_1` (proves the statement def `RNotes.PartI.Chapter08.Entry_8_2_1.literalStatement q`, the case w = omega) and `RNotes.PartI.Chapter08.Entry_8_2_1_Proof.entry_8_2_1_omega_sq` (the case w = omega^2, stated for `RNotes.PartI.Chapter08.Entry_8_2_1_Proof.entry821_lhs_omega_sq q`). Both are in module `RNotes.PartI.Chapter08.Entry_8_2_1_Proof`, which must be imported; the imported module
`RNotes.PartI.Chapter08.Entry_8_2_1` holds only the statement.
Difference: the node takes any w with w^3 = 1 and w ≠ 1; rnote fixes omega = exp(2 pi i / 3) (entry_8_2_1) and omega^2 (entry_8_2_1_omega_sq). The split w = omega or w = omega^2 needs a lemma that was not found in rnote.
Difference: the node asserts HasSum (summability included); rnote asserts an equality of tsum. Summability follows since the right side is nonzero for ‖q‖ < 1 (no factor of either product vanishes) and a non-summable tsum is 0.
Difference: rnote carries `Regular q` (every (q^3;q^3)_n ≠ 0), absent from the node; it follows from ‖q‖ < 1. entry_8_2_1 takes ‖q‖ < 1 and Regular q both as arguments and again as premises of literalStatement.
Difference: platform `qPoch` and `qPochInf` have the same bodies as rnote's `RNotes.PartI.Chapter08.Entry_8_2_1.qPoch` and `qPochInf` (definitional equality expected, unchecked).
-/
namespace RamanujanLostNotebook.PartI

private theorem entry821_primitive_cases (w : ℂ) (hw : w ^ 3 = 1)
    (hw1 : w ≠ 1) :
    w = RNotes.PartI.Chapter08.Entry_8_2_1.omega ∨
      w = RNotes.PartI.Chapter08.Entry_8_2_1.omega ^ 2 := by
  let o := RNotes.PartI.Chapter08.Entry_8_2_1.omega
  have ho3 : o ^ 3 = 1 :=
    RNotes.PartI.Chapter08.Entry_8_2_1_Proof.omega_cubed
  have ho2 : o ^ 2 + o + 1 = 0 :=
    RNotes.PartI.Chapter08.Entry_8_2_1_Proof.omega_squared_add_omega_add_one
  have hwprod : (w - 1) * (w ^ 2 + w + 1) = 0 := by
    calc
      _ = w ^ 3 - 1 := by ring
      _ = 0 := by rw [hw, sub_self]
  have hw2 : w ^ 2 + w + 1 = 0 :=
    (mul_eq_zero.mp hwprod).resolve_left (sub_ne_zero.mpr hw1)
  have hprod : (w - o) * (w - o ^ 2) = 0 := by
    calc
      _ = (w ^ 2 + w + 1) - w * (o ^ 2 + o + 1) + (o ^ 3 - 1) := by ring
      _ = 0 := by rw [hw2, ho2, ho3]; ring
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

private theorem entry821_factor_ne_zero (a b : ℂ) (ha : ‖a‖ < 1)
    (hb : ‖b‖ < 1) (n : ℕ) : 1 - a * b ^ n ≠ 0 := by
  have hn : ‖a * b ^ n‖ < 1 := by
    calc
      ‖a * b ^ n‖ = ‖a‖ * ‖b‖ ^ n := by rw [norm_mul, norm_pow]
      _ ≤ ‖a‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg b) hb.le) (norm_nonneg a)
      _ < 1 := by simpa only [mul_one] using ha
  intro h
  have he : a * b ^ n = 1 := (sub_eq_zero.mp h).symm
  rw [he, norm_one] at hn
  exact (lt_irrefl (1 : ℝ)) hn

private theorem entry821_product_ne_zero (a b : ℂ) (ha : ‖a‖ < 1)
    (hb : ‖b‖ < 1) : qPochInf a b ≠ 0 := by
  change RNotes.qPochhammerInfinity a b ≠ 0
  apply RNotes.qPochhammerInfinity_ne_zero a b hb
  intro n
  exact entry821_factor_ne_zero a b ha hb n


end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q w : ℂ) (hq : ‖q‖ < 1) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) :
    HasSum (fun n : ℕ => (-w) ^ n * q ^ (n * (n + 1) / 2) *
      qPoch (w * q) q n / qPoch (q ^ 3) (q ^ 3) n)
      (qPochInf (w * q) q * qPochInf (q ^ 2) (q ^ 3)) := by
  have hwcases := entry821_primitive_cases w hw hw1
  have hwnorm : ‖w‖ = 1 := by
    rcases hwcases with h | h
    · rw [h]
      exact RNotes.PartI.Chapter08.Entry_8_2_1_Proof.omega_norm_one
    · rw [h, norm_pow, RNotes.PartI.Chapter08.Entry_8_2_1_Proof.omega_norm_one,
        one_pow]
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hwq : ‖w * q‖ < 1 := by
    rw [norm_mul, hwnorm, one_mul]
    exact hq
  have hreg : RNotes.PartI.Chapter08.Entry_8_2_1.Regular q := by
    intro n
    change (∏ k ∈ Finset.range n, (1 - q ^ 3 * (q ^ 3) ^ k)) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr
      (fun k _ => entry821_factor_ne_zero (q ^ 3) (q ^ 3) hq3 hq3 k)
  have heq :
      (∑' n : ℕ, (-w) ^ n * q ^ (n * (n + 1) / 2) *
        qPoch (w * q) q n / qPoch (q ^ 3) (q ^ 3) n) =
      qPochInf (w * q) q * qPochInf (q ^ 2) (q ^ 3) := by
    rcases hwcases with h | h
    · rw [h]
      exact RNotes.PartI.Chapter08.Entry_8_2_1_Proof.entry_8_2_1 q hq hreg hq hreg
    · rw [h]
      exact RNotes.PartI.Chapter08.Entry_8_2_1_Proof.entry_8_2_1_omega_sq q hq hreg
  have hne : qPochInf (w * q) q * qPochInf (q ^ 2) (q ^ 3) ≠ 0 :=
    mul_ne_zero (entry821_product_ne_zero (w * q) q hwq hq)
      (entry821_product_ne_zero (q ^ 2) (q ^ 3) hq2 hq3)
  have hs : Summable (fun n : ℕ => (-w) ^ n * q ^ (n * (n + 1) / 2) *
      qPoch (w * q) q n / qPoch (q ^ 3) (q ^ 3) n) := by
    by_contra hn
    rw [tsum_eq_zero_of_not_summable hn] at heq
    exact hne heq.symm
  rw [← heq]
  exact hs.hasSum
