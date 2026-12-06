-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_2_15_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:20:09.614675+00:00
-- url     : https://prove2.me/submissions/499c8202-9aa9-47ca-bb86-94374c91933c

import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_ce.hex_87.Def_RNotes_PartI_Chapter03_Entry_3_2_15
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_15_b`

Title: Product form of the Rogers radical b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.15, p. 94.
Follows from: rnote theorem `RNotes.PartI.Chapter03.Entry_3_2_15.entry_3_2_15_v_corrected` (`√(vCorrected q ^ 2 + 1) - vCorrected q = rhs q`); statement: none (`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: the printed entry has `2v = 11 + ...` and is refuted in rnote (`RNotes.PartI.Chapter03.Entry_3_2_15.vPrinted_ne_rhs`, `Entry_3_2_15.not_literalStatement`); the node uses the corrected `2v = 1 + ...`, which is rnote's `Entry_3_2_15.vCorrected`.
Difference: node right side `q^(1/5) * Re(qPochInf ... / ...)` versus rnote real `Entry_3_2_15.rhs` with `qPochR` (cast via `RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast`); node `v` uses `(eulerF ((q^(1/5) : ℝ) : ℂ)).re` where rnote uses `qPochR (q^(1/5)) (q^(1/5))`.
Difference: extra conjuncts: three denominators `≠ 0` and seven `Multipliable` facts; the node's `u` is unused in this part.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02 (qPochR qPochR_multipliable qPochR_pos)

private theorem entry315b_hasProd (a b : ℝ) (hb : |b| < 1) :
    HasProd (fun n : ℕ => 1 - (a : ℂ) * (b : ℂ) ^ n)
      (qPochR a b : ℂ) := by
  have h : HasProd (fun n : ℕ => 1 - a * b ^ n) (qPochR a b) :=
    (qPochR_multipliable a b hb).hasProd
  have hc := h.map Complex.ofRealHom Complex.continuous_ofReal
  first
  | simpa only [Function.comp_def, Complex.ofRealHom_eq_coe,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_pow] using hc
  | simpa [Function.comp_def] using hc

private theorem entry315b_cast (a b : ℝ) (hb : |b| < 1) :
    qPochInf (a : ℂ) (b : ℂ) = (qPochR a b : ℂ) := by
  exact (entry315b_hasProd a b hb).tprod_eq

private theorem entry315b_cast_pow (q : ℝ) (m n : ℕ)
    (hn : |q ^ n| < 1) :
    qPochInf ((q : ℂ) ^ m) ((q : ℂ) ^ n) =
      (qPochR (q ^ m) (q ^ n) : ℂ) := by
  have hc := entry315b_cast (q ^ m) (q ^ n) hn
  simp only [Complex.ofReal_pow] at hc
  exact hc

private theorem entry315b_multipliable (a b : ℂ) (hb : ‖b‖ < 1) :
    Multipliable (fun k : ℕ => 1 - a * b ^ k) :=
  (RNotes.qPochhammer_converges a b hb).multipliable

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02 (qPochR qPochR_multipliable qPochR_pos)
set_option maxHeartbeats 800000 in
theorem solution (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
  let u : ℝ := (11 + (eulerF (q : ℂ)).re ^ 6 / (q * (eulerF ((q : ℂ) ^ 5)).re ^ 6)) / 2
  let v : ℝ := (1 + (eulerF ((Real.rpow q (1 / 5 : ℝ)) : ℂ)).re / (Real.rpow q (1 / 5 : ℝ) * (eulerF ((q : ℂ) ^ 5)).re)) / 2
  ((q * (((eulerF ((q : ℂ) ^ 5))).re ^ 6)) ≠ 0) ∧
  (Multipliable (fun k : ℕ => 1 - (q : ℂ) * (q : ℂ) ^ k)) ∧
  (Multipliable (fun k : ℕ => 1 - ((q : ℂ) ^ 5) * ((q : ℂ) ^ 5) ^ k)) ∧
  ((((Real.rpow q) ((1 / 5) : ℝ)) * ((eulerF ((q : ℂ) ^ 5))).re) ≠ 0) ∧
  (Multipliable (fun k : ℕ => 1 - (((Real.rpow q) ((1 / 5) : ℝ)) : ℂ) * (((Real.rpow q) ((1 / 5) : ℝ)) : ℂ) ^ k)) ∧
  ((((qPochInf ((q : ℂ) ^ 2)) ((q : ℂ) ^ 5)) * ((qPochInf ((q : ℂ) ^ 3)) ((q : ℂ) ^ 5))) ≠ 0) ∧
  (Multipliable (fun k : ℕ => 1 - (q : ℂ) * ((q : ℂ) ^ 5) ^ k)) ∧
  (Multipliable (fun k : ℕ => 1 - ((q : ℂ) ^ 4) * ((q : ℂ) ^ 5) ^ k)) ∧
  (Multipliable (fun k : ℕ => 1 - ((q : ℂ) ^ 2) * ((q : ℂ) ^ 5) ^ k)) ∧
  (Multipliable (fun k : ℕ => 1 - ((q : ℂ) ^ 3) * ((q : ℂ) ^ 5) ^ k)) ∧
  (Real.sqrt (v ^ 2 + 1) - v = Real.rpow q (1 / 5 : ℝ) * (qPochInf (q : ℂ) ((q : ℂ) ^ 5) * qPochInf ((q : ℂ) ^ 4) ((q : ℂ) ^ 5) / (qPochInf ((q : ℂ) ^ 2) ((q : ℂ) ^ 5) * qPochInf ((q : ℂ) ^ 3) ((q : ℂ) ^ 5))).re) := by
  dsimp only
  let r : ℝ := Real.rpow q (1 / 5 : ℝ)
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq _
  have hr1 : r < 1 := Real.rpow_lt_one hq.le hq1 (by norm_num)
  have hqa : |q| < 1 := by
    simpa only [abs_of_pos hq] using hq1
  have hra : |r| < 1 := by
    simpa only [abs_of_pos hr0] using hr1
  have hpa (n : ℕ) (hn : n ≠ 0) : |q ^ n| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hqa hn
  have h2 := hpa 2 (by decide)
  have h3 := hpa 3 (by decide)
  have h5 := hpa 5 (by decide)
  have hnq : ‖(q : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hqa
  have hn5 : ‖(q : ℂ) ^ (5 : ℕ)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hnq (by decide)
  have hnr : ‖(r : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hra
  have he5 : (eulerF ((q : ℂ) ^ 5)).re = qPochR (q ^ 5) (q ^ 5) := by
    rw [eulerF, entry315b_cast_pow q 5 5 h5, Complex.ofReal_re]
  have her : (eulerF (r : ℂ)).re = qPochR r r := by
    rw [eulerF, entry315b_cast r r hra, Complex.ofReal_re]
  have hE5 : qPochR (q ^ (5 : ℕ)) (q ^ (5 : ℕ)) ≠ 0 :=
    (qPochR_pos _ _ h5 h5).ne'
  have hqden : q * (eulerF ((q : ℂ) ^ 5)).re ^ 6 ≠ 0 := by
    rw [he5]
    exact mul_ne_zero hq.ne' (pow_ne_zero _ hE5)
  have hrden : r * (eulerF ((q : ℂ) ^ 5)).re ≠ 0 := by
    rw [he5]
    exact mul_ne_zero hr0.ne' hE5
  have hp1 : qPochInf (q : ℂ) ((q : ℂ) ^ 5) =
      (qPochR q (q ^ 5) : ℂ) := by
    have hc := entry315b_cast q (q ^ (5 : ℕ)) h5
    simp only [Complex.ofReal_pow] at hc
    exact hc
  have hp2 := entry315b_cast_pow q 2 5 h5
  have hp3 := entry315b_cast_pow q 3 5 h5
  have hp4 := entry315b_cast_pow q 4 5 h5
  have hpdenR : qPochR (q ^ (2 : ℕ)) (q ^ (5 : ℕ)) *
      qPochR (q ^ (3 : ℕ)) (q ^ (5 : ℕ)) ≠ 0 :=
    mul_ne_zero (qPochR_pos _ _ h2 h5).ne' (qPochR_pos _ _ h3 h5).ne'
  have hpden : qPochInf ((q : ℂ) ^ 2) ((q : ℂ) ^ 5) *
      qPochInf ((q : ℂ) ^ 3) ((q : ℂ) ^ 5) ≠ 0 := by
    rw [hp2, hp3, ← Complex.ofReal_mul]
    exact Complex.ofReal_ne_zero.mpr hpdenR
  refine ⟨hqden, entry315b_multipliable _ _ hnq,
    entry315b_multipliable _ _ hn5, hrden,
    entry315b_multipliable (r : ℂ) (r : ℂ) hnr, hpden,
    entry315b_multipliable _ _ hn5, entry315b_multipliable _ _ hn5,
    entry315b_multipliable _ _ hn5, entry315b_multipliable _ _ hn5, ?_⟩
  dsimp only [r] at her
  rw [he5, her, hp1, hp2, hp3, hp4]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  simpa only [Real.rpow_eq_pow,
    RNotes.PartI.Chapter03.Entry_3_2_15.vCorrected,
    RNotes.PartI.Chapter03.Entry_3_2_15.rhs, mul_assoc, mul_div_assoc] using
    RNotes.PartI.Chapter03.Entry_3_2_15.entry_3_2_15_v_corrected q hq hq1
