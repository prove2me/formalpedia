-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_4_2_j
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T18:18:26.894478+00:00
-- url     : https://prove2.me/submissions/ca988bfe-c846-4424-ba5e-43e1aec49191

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

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_4_2_j`

Title: Product-weighted H(q) as a Lambert series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.4.2, p. 119, eq. (4.4.16).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    rrG q ≠ 0 ∧ rrH q ≠ 0 ∧
    HasSum (ch04LambertTerm 10 2 3 q) (eulerF (q ^ 5) ^ 2 * (rrH q)) := by
  have hG := entry_3_2_2_a q hq
  have hH := entry_3_2_2_b q hq
  refine ⟨?_, ?_, ?_⟩
  · rw [hG.2.2.2.2.2]
    exact div_ne_zero one_ne_zero hG.2.1
  · rw [hH.2.2.2.2.2]
    exact div_ne_zero one_ne_zero hH.2.1
  have hp (k : ℕ) (hk : 0 < k) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  let P (k : ℕ) := RNotes.qPochhammerInfinity (q ^ k) (q ^ 10)
  have hP (k : ℕ) (hk : 0 < k) : P k ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (hp k hk) (hp 10 (by decide))
  have hsplit (k : ℕ) :
      qPochInf (q ^ k) (q ^ 5) = P k * P (k + 5) := by
    change RNotes.qPochhammerInfinity (q ^ k) (q ^ 5) = _
    have hs := RNotes.qPochhammerInfinity_even_odd (q ^ k) (q ^ 5) (hp 5 (by decide))
    simpa only [P, pow_add, ← pow_mul] using hs
  have hE : eulerF (q ^ 5) = P 5 * P 10 := hsplit 5
  have hHprod : rrH q = 1 / ((P 2 * P 7) * (P 3 * P 8)) := by
    rw [hH.2.2.2.2.2, hsplit 2, hsplit 3]
  have ha1 : q ^ 3 ≠ 1 := by
    intro he
    have hlt := hp 3 (by decide)
    simp [he] at hlt
  have hd : 1 - q ^ 3 ≠ 0 := sub_ne_zero.mpr ha1.symm
  have h13 : q ^ 3 * q ^ 10 = q ^ 13 := by ring
  have h5 : q ^ 3 * q ^ 2 = q ^ 5 := by ring
  have h7 : q ^ 10 / q ^ 3 = q ^ 7 := by field_simp [hq0] <;> ring
  have h8 : q ^ 10 / q ^ 2 = q ^ 8 := by field_simp [hq0] <;> ring
  have hK := RNotes.PartIII.Chapter04.Entry_4_2_2.kronecker_hasSum
    (q ^ 3) (q ^ 10) (q ^ 2) (pow_ne_zero _ hq0) (pow_ne_zero _ hq0)
    (hp 10 (by decide)) (by rw [h13]; exact hp 13 (by decide))
    (by rw [h7]; exact hp 7 (by decide)) (pow_ne_zero _ hq0)
    (hp 2 (by decide)) (by rw [h8]; exact hp 8 (by decide)) ha1
  have hshift : P 3 = (1 - q ^ 3) * P 13 := by
    simp only [P, ← h13]
    simpa [RNotes.Upstream.finiteQPoch] using
      RNotes.qPochhammerInfinity_eq_finite_mul_shift (q ^ 3) (q ^ 10) (hp 10 (by decide)) 1
  have hv : RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
      (q ^ 3) (q ^ 3 * q ^ 10) (q ^ 10) (q ^ 2) =
      (1 - q ^ 3) * (eulerF (q ^ 5) ^ 2 * rrH q) := by
    unfold RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
    rw [show q ^ 3 * q ^ 10 / q ^ 3 = q ^ 10 by field_simp [hq0] <;> ring,
      show q ^ 10 / (q ^ 3 * q ^ 2) = q ^ 5 by field_simp [hq0] <;> ring,
      show q ^ 3 * q ^ 10 / (q ^ 3 * q ^ 2) = q ^ 8 by field_simp [hq0] <;> ring,
      h7, h5, h13, hE, hHprod]
    change P 10 * P 10 * P 5 * P 5 / (P 13 * P 7 * P 2 * P 8) =
      (1 - q ^ 3) * ((P 5 * P 10) ^ 2 * (1 / ((P 2 * P 7) * (P 3 * P 8))))
    rw [hshift]
    field_simp [hd, hP 2 (by decide), hP 7 (by decide), hP 8 (by decide),
      hP 13 (by decide)] <;> ring
  rw [hv] at hK
  have h := hK.mul_left (1 - q ^ 3)⁻¹
  have hc (w : ℂ) : (1 - q ^ 3)⁻¹ * ((1 - q ^ 3) * w) = w := by
    rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  rw [hc (eulerF (q ^ 5) ^ 2 * rrH q)] at h
  apply h.congr_fun
  intro n
  unfold ch04LambertTerm
  have hn (k : ℕ) : q ^ ((k : ℤ) * n) = (q ^ k) ^ n := by
    rw [zpow_mul, zpow_natCast]
  rw [zpow_add₀ hq0, hn 10, hn 2]
  simp only [zpow_natCast, div_eq_mul_inv]
  rw [mul_comm ((q ^ 10) ^ n) (q ^ 3)]
  calc
    _ = ((1 - q ^ 3)⁻¹ * (1 - q ^ 3)) *
        ((q ^ 2) ^ n * (1 - q ^ 3 * (q ^ 10) ^ n)⁻¹) := by
          rw [inv_mul_cancel₀ hd, one_mul]
    _ = _ := by simp only [mul_assoc, mul_left_comm, mul_comm]
