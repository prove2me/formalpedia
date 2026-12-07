-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_5_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T18:40:18.726089+00:00
-- url     : https://prove2.me/submissions/c7a39800-7f80-4b82-aefb-68c811ddc2ea

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Theorems.hex_6b.hex_c9.Thm_RamanujanLostNotebook_PartI_entry_9_5_1
import Definitions.hex_a5.hex_6f.Def_RNotes_PartI_Chapter09_Entry_9_5_1
import Definitions.hex_71.hex_f5.Def_RNotes_PartI_Chapter09_Entry_9_2_5
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_5_4`

Title: Sign-reversed even-square companion.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.5.4, p. 238, eq. (9.5.3).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ n) * (q ^ n)) / (qPoch q (q ^ 2) (n + 1)))) ∧
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ n) * (q ^ (((6 * n) * n) + (4 * n)))) * (1 + (q ^ ((4 * n) + 2))))) ∧
    (∑' n : ℕ, ((((-1 : ℂ) ^ n) * (q ^ n)) / (qPoch q (q ^ 2) (n + 1)))) = (∑' n : ℕ, ((((-1 : ℂ) ^ n) * (q ^ (((6 * n) * n) + (4 * n)))) * (1 + (q ^ ((4 * n) + 2))))) := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hd (k : ℕ) : 1 + (-1 : ℂ) * (q ^ 2) ^ (2*k+1) ≠ 0 := by
    intro h
    have he : (q ^ 2) ^ (2*k+1) = 1 := by linear_combination -h
    have hn : ‖(q ^ 2) ^ (2*k+1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hQ (by omega)
    rw [he, norm_one] at hn
    exact (lt_irrefl _ hn)
  obtain ⟨hs, hr, he⟩ := entry_9_5_1 (q^2) (-1) hQ hd
  have hP (a r : ℂ) (n : ℕ) :
      qPoch a r n = RNotes.Upstream.finiteQPoch a r n :=
    (RNotes.finiteQPoch_eq_prod_range a r n).symm
  have hL (n : ℕ) :
      RNotes.PartI.Chapter09.Entry_9_2_5.literalLeftTerm 1 q n =
        (-1 : ℂ)^n*q^n/qPoch q (q^2) (n+1) := by
    simp [RNotes.PartI.Chapter09.Entry_9_2_5.literalLeftTerm, hP]
  have hmid (n : ℕ) :
      (((-1 : ℂ)^n * (-1 : ℂ)^(2*n)) * (q^2)^(n*(n+1))) /
        qPoch (-(-1 : ℂ)*(q^2)) ((q^2)^2) (n+1) =
      RNotes.PartI.Chapter09.Entry_9_2_5.literalRightTerm 1 q n := by
    have hsign : (-1 : ℂ)^(2*n) = 1 := by rw [pow_mul]; norm_num
    rw [hsign, mul_one, ← pow_mul, hP]
    unfold RNotes.PartI.Chapter09.Entry_9_2_5.literalRightTerm
    simp only [one_pow, mul_one, neg_neg, one_mul]
    rw [show (q^2)^2 = q^4 by ring,
      show 2*(n*(n+1)) = 2*n^2+2*n by ring]
  have hright (n : ℕ) :
      (-1 : ℂ)^(3*n) * (q^2)^(3*n*n+2*n) *
        (1-(-1 : ℂ)*(q^2)^(2*n+1)) =
      (-1 : ℂ)^n*q^(6*n*n+4*n)*(1+q^(4*n+2)) := by
    have hsign : (-1 : ℂ)^(3*n) = (-1 : ℂ)^n := by
      rw [pow_mul]
      norm_num
    rw [hsign, ← pow_mul, ← pow_mul]
    rw [show 2*(3*n*n+2*n) = 6*n*n+4*n by ring,
      show 2*(2*n+1) = 4*n+2 by ring]
    ring
  have hRFdom : RNotes.PartII.Chapter01.RogersFine.sourceDomain (q^2) (-q) :=
    ⟨hQ, by simpa only [norm_neg] using hq⟩
  have hRFden : RNotes.PartII.Chapter01.RogersFine.DenominatorAdmissible
      (q^3) (q^2) := by
    intro n
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one (q^3) (q^2)
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)) hQ n
  have hleftSum : Summable (RNotes.PartI.Chapter09.Entry_9_2_5.literalLeftTerm 1 q) := by
    have h := RNotes.PartII.Chapter01.RogersFine.leftTerm_summable
      0 (q^3) (q^2) (-q) hRFdom hRFden
    have hh := h.div_const (1-q)
    apply hh.congr
    intro n
    simpa only [one_mul] using
      (RNotes.PartI.Chapter09.Entry_9_2_5.leftTerm_eq 1 q n).symm
  refine ⟨hleftSum.congr hL, hr.congr hright, ?_⟩
  have hid := RNotes.PartI.Chapter09.Entry_9_2_5.identity 1 q hq
    (by simpa only [one_mul] using hq)
  unfold RNotes.PartI.Chapter09.Entry_9_2_5.literalStatement at hid
  calc
    _ = ∑' n, RNotes.PartI.Chapter09.Entry_9_2_5.literalLeftTerm 1 q n :=
      tsum_congr (fun n => (hL n).symm)
    _ = ∑' n, RNotes.PartI.Chapter09.Entry_9_2_5.literalRightTerm 1 q n := hid
    _ = _ := by
      rw [← tsum_congr hmid, he]
      exact tsum_congr hright
