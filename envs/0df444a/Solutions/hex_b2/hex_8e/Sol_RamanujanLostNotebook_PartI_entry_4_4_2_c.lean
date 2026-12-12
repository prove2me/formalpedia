-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_4_2_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T00:25:41.153605+00:00
-- url     : https://prove2.me/submissions/70b4ef15-ca3f-4207-9223-1a4ceeb552a1

import Definitions.hex_b4.hex_d2.Def_RamanujanLostNotebook_PartI_ch04_ch04LambertTerm
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Theorems.hex_09.hex_6a.Thm_RamanujanLostNotebook_PartI_entry_3_2_2_a
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Theorems.hex_22.hex_07.Thm_RamanujanLostNotebook_PartI_entry_3_2_2_b
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_4_2_c`

Title: Product-weighted G(q)²/H(q) as a Lambert series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.4.2, p. 119, eq. (4.4.9).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    rrG q ≠ 0 ∧ rrH q ≠ 0 ∧
    HasSum (ch04LambertTerm 5 1 1 q) (eulerF (q ^ 5) ^ 2 * (rrG q ^ 2 / rrH q)) := by
  let P (k : ℕ) := RNotes.qPochhammerInfinity (q ^ k) (q ^ 5)
  have hp (k : ℕ) (hk : 0 < k) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hP (k : ℕ) (hk : 0 < k) : P k ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (hp k hk) (hp 5 (by decide))
  have hG : rrG q = 1 / (P 1 * P 4) :=
    (entry_3_2_2_a q hq).2.2.2.2.2
  have hH : rrH q = 1 / (P 2 * P 3) :=
    (entry_3_2_2_b q hq).2.2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [hG]
    exact div_ne_zero one_ne_zero (mul_ne_zero (hP 1 (by decide)) (hP 4 (by decide)))
  · rw [hH]
    exact div_ne_zero one_ne_zero (mul_ne_zero (hP 2 (by decide)) (hP 3 (by decide)))
  have h1 : q ≠ 1 := by
    intro he
    have hh := hq
    rw [he, norm_one] at hh
    exact (lt_irrefl 1) hh
  have hd : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h51 : q ^ 5 / q = q ^ 4 := by field_simp [hq0] <;> ring
  have h52 : q ^ 5 / (q * q) = q ^ 3 := by field_simp [hq0] <;> ring
  have h7 : q * q ^ 5 = q ^ 6 := by ring
  have h4 : q * q = q ^ 2 := by ring
  have hK := RNotes.PartIII.Chapter04.Entry_4_2_2.kronecker_hasSum
    q (q ^ 5) q hq0 (pow_ne_zero _ hq0) (hp 5 (by decide))
    (by rw [h7]; exact hp 6 (by decide)) (by rw [h51]; exact hp 4 (by decide))
    hq0 hq (by rw [h51]; exact hp 4 (by decide)) h1
  have hs : RNotes.qPochhammerInfinity q (q ^ 5) =
      (1 - q) * RNotes.qPochhammerInfinity (q ^ 6) (q ^ 5) := by
    have ht : RNotes.qPochhammerInfinity q (q ^ 5) =
        (1 - q) * RNotes.qPochhammerInfinity (q * q ^ 5) (q ^ 5) := by
      simpa [RNotes.Upstream.finiteQPoch] using
        RNotes.qPochhammerInfinity_eq_finite_mul_shift q (q ^ 5) (hp 5 (by decide)) 1
    rw [h7] at ht
    exact ht
  have hE : eulerF (q ^ 5) = P 5 := by
    unfold P eulerF
    first
    | rfl
    | simp only [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor,
        pow_succ, mul_comm]
    | unfold RNotes.qPochhammerInfinity
      apply tprod_congr
      intro k
      simp [RNotes.qPochhammerFactor, pow_succ, mul_comm]
  have hPq : RNotes.qPochhammerInfinity q (q ^ 5) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hq (hp 5 (by decide))
  have hP2 : RNotes.qPochhammerInfinity (q ^ 2) (q ^ 5) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (hp 2 (by decide)) (hp 5 (by decide))
  have hP3 : RNotes.qPochhammerInfinity (q ^ 3) (q ^ 5) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (hp 3 (by decide)) (hp 5 (by decide))
  have hP4 : RNotes.qPochhammerInfinity (q ^ 4) (q ^ 5) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (hp 4 (by decide)) (hp 5 (by decide))
  have hP5 : RNotes.qPochhammerInfinity (q ^ 5) (q ^ 5) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (hp 5 (by decide)) (hp 5 (by decide))
  have hP6 : RNotes.qPochhammerInfinity (q ^ 6) (q ^ 5) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (hp 6 (by decide)) (hp 5 (by decide))
  have hv : RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
      q (q * q ^ 5) (q ^ 5) q =
      (1 - q) * (eulerF (q ^ 5) ^ 2 * (rrG q ^ 2 / rrH q)) := by
    unfold RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
    rw [show q * q ^ 5 / q = q ^ 5 by field_simp [hq0],
      show q ^ 5 / (q * q) = q ^ 3 by field_simp [hq0] <;> ring,
      show q * q ^ 5 / (q * q) = q ^ 4 by field_simp [hq0] <;> ring,
      h51, h4, h7, hG, hH, hE]
    simp only [P, pow_one]
    rw [hs]
    field_simp [hd, hPq, hP2, hP3, hP4, hP5, hP6] <;> ring
  rw [hv] at hK
  have h := hK.mul_left (1 - q)⁻¹
  have hc (w : ℂ) : (1 - q)⁻¹ * ((1 - q) * w) = w := by
    rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  rw [hc (eulerF (q ^ 5) ^ 2 * (rrG q ^ 2 / rrH q))] at h
  apply h.congr_fun
  intro n
  unfold ch04LambertTerm
  have hn (k : ℕ) : q ^ ((k : ℤ) * n) = (q ^ k) ^ n := by
    rw [zpow_mul, zpow_natCast]
  rw [show ((1:ℕ):ℤ) * n = n by norm_num]
  rw [zpow_add₀ hq0, hn 5, zpow_natCast, pow_one]
  rw [mul_comm ((q ^ 5) ^ n) q, div_mul_eq_mul_div, ← mul_div_assoc,
    inv_mul_cancel_left₀ hd]
