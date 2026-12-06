-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_2_15_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:19:41.613412+00:00
-- url     : https://prove2.me/submissions/bb5f658e-6f31-40f1-9e76-7fae576c1d37

import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_ce.hex_87.Def_RNotes_PartI_Chapter03_Entry_3_2_15
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_15_a`

Title: Product form of the Rogers radical a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.15, p. 94.
Follows from: rnote theorem `RNotes.PartI.Chapter03.Entry_3_2_15.entry_3_2_15_u` (`(√(u q ^ 2 + 1) - u q) ^ (1/5) = rhs q`); statement: none (`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: node right side `q^(1/5) * Re(qPochInf ... / ...)` over complex products; rnote `Entry_3_2_15.rhs q` uses real `qPochR`. Cast via `RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast` (rnote's own cast lemmas in this file are private).
Difference: node `u` uses `(eulerF (q : ℂ)).re` and `(eulerF ((q : ℂ) ^ 5)).re` where rnote `Entry_3_2_15.u` uses `qPochR q q`, `qPochR (q^5) (q^5)`.
Difference: extra conjuncts: three denominators `≠ 0` and seven `Multipliable` facts; the node's `v` is unused in this part.
Difference: the node writes `Real.rpow x (1 / 5)` where rnote writes `x ^ ((1 : ℝ) / 5)` (same function).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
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
  (Real.rpow (Real.sqrt (u ^ 2 + 1) - u) (1 / 5 : ℝ) = Real.rpow q (1 / 5 : ℝ) * (qPochInf (q : ℂ) ((q : ℂ) ^ 5) * qPochInf ((q : ℂ) ^ 4) ((q : ℂ) ^ 5) / (qPochInf ((q : ℂ) ^ 2) ((q : ℂ) ^ 5) * qPochInf ((q : ℂ) ^ 3) ((q : ℂ) ^ 5))).re) := by
  dsimp only
  have hqabs : |q| < 1 := by
    simpa only [abs_of_pos hq] using hq1
  have hpow (n : ℕ) (hn : n ≠ 0) : |q^n| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hqabs hn
  have hq5 := hpow 5 (by decide)
  have hr0 : 0 < Real.rpow q (1 / 5 : ℝ) :=
    Real.rpow_pos_of_pos hq _
  have hr1 : Real.rpow q (1 / 5 : ℝ) < 1 :=
    Real.rpow_lt_one hq.le hq1 (by norm_num)
  have hnq : ‖(q : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hqabs
  have hn5 : ‖(q : ℂ)^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hnq (by decide)
  have hnr : ‖(Real.rpow q (1 / 5 : ℝ) : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] using hr1
  have hcast (a b : ℝ) (hb : |b| < 1) :
      (RNotes.PartI.Chapter02.qPochR a b : ℂ) =
        qPochInf (a : ℂ) (b : ℂ) := by
    have hm := (RNotes.PartI.Chapter02.qPochR_multipliable a b hb).map_tprod
      Complex.ofRealHom Complex.continuous_ofReal
    calc
      (RNotes.PartI.Chapter02.qPochR a b : ℂ) =
          ∏' n : ℕ, Complex.ofRealHom (1 - a*b^n) := hm
      _ = qPochInf (a : ℂ) (b : ℂ) := by
        unfold qPochInf
        apply tprod_congr
        intro n
        simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_sub,
          Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow]
  have hPq := hcast q q hqabs
  have hP5 := hcast (q^5) (q^5) hq5
  have hP1 := hcast q (q^5) hq5
  have hP2 := hcast (q^2) (q^5) hq5
  have hP3 := hcast (q^3) (q^5) hq5
  have hP4 := hcast (q^4) (q^5) hq5
  simp only [Complex.ofReal_pow] at hP5 hP1 hP2 hP3 hP4
  have hE1 : (eulerF (q : ℂ)).re = RNotes.PartI.Chapter02.qPochR q q := by
    rw [eulerF, ← hPq, Complex.ofReal_re]
  have hE5 : (eulerF ((q : ℂ)^5)).re =
      RNotes.PartI.Chapter02.qPochR (q^5) (q^5) := by
    rw [eulerF, ← hP5, Complex.ofReal_re]
  have hE5ne : (eulerF ((q : ℂ)^5)).re ≠ 0 := by
    rw [hE5]
    exact RNotes.PartI.Chapter02.qPochR_ne_zero _ _ hq5 hq5
  have hB2 : qPochInf ((q : ℂ)^2) ((q : ℂ)^5) ≠ 0 := by
    rw [← hP2]
    exact_mod_cast (RNotes.PartI.Chapter02.qPochR_ne_zero
      (q^2) (q^5) (hpow 2 (by decide)) hq5)
  have hB3 : qPochInf ((q : ℂ)^3) ((q : ℂ)^5) ≠ 0 := by
    rw [← hP3]
    exact_mod_cast (RNotes.PartI.Chapter02.qPochR_ne_zero
      (q^3) (q^5) (hpow 3 (by decide)) hq5)
  have hM (a b : ℂ) (hb : ‖b‖ < 1) :
      Multipliable (fun k : ℕ => 1 - a*b^k) := by
    exact (RNotes.qPochhammer_converges a b hb).multipliable
  refine ⟨mul_ne_zero hq.ne' (pow_ne_zero 6 hE5ne),
    hM _ _ hnq, hM _ _ hn5,
    mul_ne_zero hr0.ne' hE5ne, hM _ _ hnr,
    mul_ne_zero hB2 hB3,
    hM _ _ hn5, hM _ _ hn5, hM _ _ hn5, hM _ _ hn5, ?_⟩
  rw [hE1, hE5, ← hP1, ← hP4, ← hP2, ← hP3]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  simpa only [Real.rpow_eq_pow, RNotes.PartI.Chapter03.Entry_3_2_15.u,
    RNotes.PartI.Chapter03.Entry_3_2_15.rhs, mul_div_assoc, mul_assoc] using
    RNotes.PartI.Chapter03.Entry_3_2_15.entry_3_2_15_u q hq hq1
