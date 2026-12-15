-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_15_9_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T01:23:10.84486+00:00
-- url     : https://prove2.me/submissions/fca51b35-ce54-4057-ba18-11bbee955fc0

import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_4d.hex_84.Def_RamanujanLostNotebook_PartI_ch15_ch15P35
import Definitions.hex_20.hex_cb.Def_RamanujanLostNotebook_PartI_ch15_ch15Q35
import Definitions.hex_09.hex_63.Def_RamanujanLostNotebook_PartI_ch15_ch15V35
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_76.hex_c5.Def_RamanujanLostNotebook_PartI_ch17_ch17EtaQuotient
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Theorems.hex_04.hex_29.Thm_RamanujanLostNotebook_PartI_entry_17_2_5
import Definitions.hex_9a.hex_1b.Def_RNotes_PartI_Chapter17_Entry_17_2_5
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_15_9_2`

Title: A second degree-thirty-five quotient relation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Lemma 15.9.2, p. 361, unnumbered.
Follows from: `RNotes.PartI.Chapter17.Entry_17_2_5.entry_17_2_5` at `w = log q`, with
`u = ch15P35 q`, `v = ch15Q35 q`, `u / v = ch15V35 q`.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02.T1RRAnalytic (poch_cast)
open RNotes.PartI.Chapter02 (qPochR qPochR_pos)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02.T1RRAnalytic (poch_cast)
open RNotes.PartI.Chapter02 (qPochR qPochR_pos)
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (ch15P35 q * ch15Q35 q) ^ 3 + 125 / (ch15P35 q * ch15Q35 q) ^ 3 = (1 / ch15V35 q ^ 4 - ch15V35 q ^ 4) - 7 * (1 / ch15V35 q ^ 3 + ch15V35 q ^ 3) + 7 * (1 / ch15V35 q ^ 2 - ch15V35 q ^ 2) + 14 * (1 / ch15V35 q + ch15V35 q) := by
  have hqabs : |q| < 1 := by rw [abs_of_pos hq0]; exact hq1
  have hqpow_abs : ∀ n : ℕ, n ≠ 0 → |q ^ n| < 1 := by
    intro n hn
    rw [abs_of_nonneg (pow_nonneg hq0.le _)]
    exact pow_lt_one₀ hq0.le hq1 hn
  -- `ch15F` is the real Euler product.
  have hF : ∀ t : ℝ, |t| < 1 → (ch15F t : ℂ) = eulerF (t : ℂ) := by
    intro t ht
    have h1 : ch15F t = qPochR t t := by
      change (RNotes.qPochhammerInfinity (t : ℂ) (t : ℂ)).re = _
      rw [← poch_cast t t ht, Complex.ofReal_re]
    rw [h1]
    change (qPochR t t : ℂ) = RNotes.qPochhammerInfinity (t : ℂ) (t : ℂ)
    exact poch_cast t t ht
  have hFpos : ∀ t : ℝ, |t| < 1 → 0 < ch15F t := by
    intro t ht
    have h1 : ch15F t = qPochR t t := by
      change (RNotes.qPochhammerInfinity (t : ℂ) (t : ℂ)).re = _
      rw [← poch_cast t t ht, Complex.ofReal_re]
    rw [h1]
    exact qPochR_pos t t ht ht
  -- The exponential coordinate.
  let w : ℂ := (Real.log q : ℂ)
  have hw : w.re < 0 := by
    change Real.log q < 0
    exact Real.log_neg hq0 hq1
  have hexp : ∀ a : ℝ, Complex.exp ((a : ℂ) * w) = ((q ^ a : ℝ) : ℂ) := by
    intro a
    have haw : (a : ℂ) * w = ((a * Real.log q : ℝ) : ℂ) := by
      simp [w]
    rw [haw, ← Complex.ofReal_exp]
    rw [show a * Real.log q = Real.log q * a by ring, ← Real.rpow_def_of_pos hq0]
  -- The two eta quotients are the complex casts of `ch15P35` and `ch15Q35`.
  have hu : ch17EtaQuotient w 1 5 (1 / 6) = (ch15P35 q : ℂ) := by
    unfold ch17EtaQuotient ch15P35
    rw [hexp 1, hexp 5, hexp (1 / 6)]
    have hq1 : q ^ (1 : ℝ) = q := Real.rpow_one q
    have hq5 : q ^ (5 : ℝ) = q ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hq1, hq5]
    push_cast
    rw [← Complex.ofReal_pow]
    rw [hF q hqabs, hF (q ^ 5) (hqpow_abs 5 (by norm_num))]
    rw [show q ^ (1 / 6 : ℝ) = Real.rpow q (1 / 6) by rfl]
  have hv : ch17EtaQuotient w 7 35 (7 / 6) = (ch15Q35 q : ℂ) := by
    unfold ch17EtaQuotient ch15Q35
    rw [hexp 7, hexp 35, hexp (7 / 6)]
    have hq7 : q ^ (7 : ℝ) = q ^ 7 := by
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hq35 : q ^ (35 : ℝ) = q ^ 35 := by
      rw [show (35 : ℝ) = ((35 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hq7, hq35]
    push_cast
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow]
    rw [hF (q ^ 7) (hqpow_abs 7 (by norm_num)),
      hF (q ^ 35) (hqpow_abs 35 (by norm_num))]
    rw [show q ^ (7 / 6 : ℝ) = Real.rpow q (7 / 6) by rfl]
  -- Their quotient is the complex cast of `ch15V35`.
  have hq76 : q ^ (7 / 6 : ℝ) = q * q ^ (1 / 6 : ℝ) := by
    rw [show (7 / 6 : ℝ) = 1 + 1 / 6 by norm_num, Real.rpow_add hq0]
    simp [Real.rpow_one]
  have hPQ : ch15P35 q / ch15Q35 q = ch15V35 q := by
    unfold ch15P35 ch15Q35 ch15V35
    change ch15F q / (q ^ (1 / 6 : ℝ) * ch15F (q ^ 5)) /
        (ch15F (q ^ 7) / (q ^ (7 / 6 : ℝ) * ch15F (q ^ 35))) =
      q * ch15F q * ch15F (q ^ 35) / (ch15F (q ^ 5) * ch15F (q ^ 7))
    rw [hq76]
    have hq16 : q ^ (1 / 6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
    have hF5 : ch15F (q ^ 5) ≠ 0 := (hFpos (q ^ 5) (hqpow_abs 5 (by norm_num))).ne'
    have hF7 : ch15F (q ^ 7) ≠ 0 := (hFpos (q ^ 7) (hqpow_abs 7 (by norm_num))).ne'
    have hF35 : ch15F (q ^ 35) ≠ 0 := (hFpos (q ^ 35) (hqpow_abs 35 (by norm_num))).ne'
    field_simp [hq0.ne', hq16, hF5, hF7, hF35]
  have hQP : ch15Q35 q / ch15P35 q = (ch15V35 q)⁻¹ := by
    rw [← hPQ, inv_div]
  have huv' : (ch15P35 q : ℂ) / (ch15Q35 q : ℂ) = (ch15V35 q : ℂ) := by
    rw [← Complex.ofReal_div, hPQ]
  have hvu' : (ch15Q35 q : ℂ) / (ch15P35 q : ℂ) = ((ch15V35 q : ℂ))⁻¹ := by
    rw [← Complex.ofReal_div, hQP, Complex.ofReal_inv]
  -- The complex identity, transported to `ch15P35`, `ch15Q35`, `ch15V35`.
  have hmain := entry_17_2_5 w hw
  dsimp only at hmain
  rw [hu, hv, huv', hvu'] at hmain
  apply Complex.ofReal_injective
  push_cast
  ring_nf at hmain ⊢
  exact hmain

