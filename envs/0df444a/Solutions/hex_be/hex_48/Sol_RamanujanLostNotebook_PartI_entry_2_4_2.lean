-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_2_4_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:16:34.808475+00:00
-- url     : https://prove2.me/submissions/bf5a1696-63fd-4211-945a-171ffde62438

import Definitions.hex_23.hex_49.Def_RamanujanLostNotebook_PartI_ch02_ch02S
import Definitions.hex_8e.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02SReal
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_59.hex_c6.Def_RNotes_PartI_Chapter02_Entry_2_4_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_2_4_2`

Title: Fifth power at exp(-pi*sqrt(9/5)).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.4.2, p. 73.
Follows from: rnote theorem `RNotes.PartI.Chapter02.Entry_2_4_2.entry_2_4_2_value` (`S q₀ ^ 5 = value`; uses `Entry_2_4_2.K9_value`); statement: none (`RNotes/PartI/Chapter02/Statements.lean` holds only source locators).
Difference: platform `ch02SReal q` is the real part of `q^(1/5) * rrH (-q) / rrG (-q)` (series quotient, real fifth root); rnote `RNotes.PartI.Chapter02.S q` is the `limUnder` of the continued-fraction approximants `srApprox q`. Link: `RNotes.PartI.Chapter03.RRThetaBridge.S_eq_rrUnit` (`S q = q^(1/5) * rrUnitR (-q)`) and `RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_ofReal_eq_rrUnit`, plus agreement of platform `rrG`/`rrH` (`q ^ (n ^ 2)`, `qPoch q q n`) with rnote
`RNotes.PartI.Chapter03.G`/`H` (`q ^ (n * n)`, `RNotes.Upstream.finiteQPochhammer q n`), unchecked.
Difference: extra conjunct `rrG (-q₀) ≠ 0`, not in the rnote statement; rnote has `RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk` for its own `G`.
Difference: rnote names `a = 2√15`, `b = 3√5 - 1`, `c = ((a + b)/(a - b) * (5√5) - 11)/2`; the node inlines them, groups `((a + b)/(a - b) * 5) * √5` (ring) and writes `c * c` for `c ^ 2`.
Difference: extra conjuncts `a - b ≠ 0`, `0 ≤ 9 / 5`, `0 ≤ c * c + 1` (elementary).
Note: the rnote module `RNotes.PartI.Chapter02.Entry_2_4_2` (or a module it imports) does not compile at the pinned toolchain, so it is not imported here; the stub compiles on its own. Import it once it builds.
-/
namespace RamanujanLostNotebook.PartI

private theorem entry242_poch_agree (q : ℂ) (n : ℕ) :
    qPoch q q n = RNotes.Upstream.finiteQPochhammer q n := by
  induction n with
  | zero =>
      simp [qPoch, RNotes.Upstream.finiteQPochhammer, RNotesQseries.qPochhammer]
  | succ n ih =>
      change (∏ k ∈ Finset.range (n + 1), (1 - q * q ^ k)) =
        RNotes.Upstream.finiteQPochhammer q n * (1 - q ^ (n + 1))
      rw [Finset.prod_range_succ]
      change qPoch q q n * (1 - q * q ^ n) = _
      rw [ih, pow_succ, mul_comm (q ^ n) q]

private theorem entry242_G_agree (q : ℂ) :
    rrG q = RNotes.PartI.Chapter03.G q := by
  unfold rrG RNotes.PartI.Chapter03.G
  apply tsum_congr
  intro n
  rw [entry242_poch_agree, pow_two]

private theorem entry242_H_agree (q : ℂ) :
    rrH q = RNotes.PartI.Chapter03.H q := by
  unfold rrH RNotes.PartI.Chapter03.H
  apply tsum_congr
  intro n
  rw [entry242_poch_agree, show n ^ 2 + n = n * (n + 1) by ring]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  :
    (rrG (((-Real.exp (((-Real.pi) * Real.sqrt ((9 / 5))))) : ℂ))) ≠ 0 ∧
    (((2 * Real.sqrt (15)) - ((3 * Real.sqrt (5)) - 1))) ≠ 0 ∧
    0 ≤ (9 / 5 : ℝ) ∧
    0 ≤ ((((((((((2 * Real.sqrt (15)) + ((3 * Real.sqrt (5)) - 1)) / ((2 * Real.sqrt (15)) - ((3 * Real.sqrt (5)) - 1))) * 5) * Real.sqrt (5)) - 11) / 2) * (((((((2 * Real.sqrt (15)) + ((3 * Real.sqrt (5)) - 1)) / ((2 * Real.sqrt (15)) - ((3 * Real.sqrt (5)) - 1))) * 5) * Real.sqrt (5)) - 11) / 2)) + 1)) ∧
    (ch02SReal (Real.exp (((-Real.pi) * Real.sqrt ((9 / 5))))) ^ 5) =
      (Real.sqrt ((((((((((2 * Real.sqrt (15)) + ((3 * Real.sqrt (5)) - 1)) / ((2 * Real.sqrt (15)) - ((3 * Real.sqrt (5)) - 1))) * 5) * Real.sqrt (5)) - 11) / 2) * (((((((2 * Real.sqrt (15)) + ((3 * Real.sqrt (5)) - 1)) / ((2 * Real.sqrt (15)) - ((3 * Real.sqrt (5)) - 1))) * 5) * Real.sqrt (5)) - 11) / 2)) + 1)) - (((((((2 * Real.sqrt (15)) + ((3 * Real.sqrt (5)) - 1)) / ((2 * Real.sqrt (15)) - ((3 * Real.sqrt (5)) - 1))) * 5) * Real.sqrt (5)) - 11) / 2)) := by
  let q : ℝ := RNotes.PartI.Chapter02.Entry_2_4_2.q₀
  let c : ℝ := (((2 * Real.sqrt 15 + (3 * Real.sqrt 5 - 1)) /
    (2 * Real.sqrt 15 - (3 * Real.sqrt 5 - 1)) * 5) * Real.sqrt 5 - 11) / 2
  have hq : 0 < q := by
    change 0 < Real.exp (-Real.pi * Real.sqrt (9 / 5))
    exact Real.exp_pos _
  have hq1 : q < 1 := by
    change Real.exp (-Real.pi * Real.sqrt (9 / 5)) < 1
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos)
      (Real.sqrt_pos.2 (by norm_num))
  have hdisk : ‖(-(q : ℂ))‖ < 1 := by
    simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] using hq1
  have hG : rrG (-(q : ℂ)) ≠ 0 := by
    rw [entry242_G_agree]
    exact RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk _ hdisk
  have h15 : (3 : ℝ) < Real.sqrt 15 := by
    by_contra! hh
    have hm := mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ 3 + Real.sqrt (15 : ℝ) by positivity)
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15), hm]
  have h5 : Real.sqrt (5 : ℝ) < 7 / 3 := by
    by_contra! hh
    have hm := mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ Real.sqrt (5 : ℝ) + 7 / 3 by positivity)
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), hm]
  have hden : (2 * Real.sqrt 15 - (3 * Real.sqrt 5 - 1) : ℝ) ≠ 0 :=
    ne_of_gt (by linarith only [h15, h5])
  have hfrac : 0 ≤ (9 / 5 : ℝ) := by norm_num
  have hrad : 0 ≤ c * c + 1 := by
    linarith only [mul_self_nonneg c]
  have hc : RNotes.PartI.Chapter02.Entry_2_4_2.c = c := by
    unfold RNotes.PartI.Chapter02.Entry_2_4_2.c
      RNotes.PartI.Chapter02.Entry_2_4_2.a RNotes.PartI.Chapter02.Entry_2_4_2.b
    dsimp only [c]
    ring
  have hS : ch02SReal q = RNotes.PartI.Chapter02.S q := by
    calc
      ch02SReal q =
          q ^ ((1 : ℝ) / 5) *
            (RNotes.PartI.Chapter03.H (-(q : ℂ)) /
              RNotes.PartI.Chapter03.G (-(q : ℂ))).re := by
        unfold ch02SReal ch02S
        rw [entry242_H_agree, entry242_G_agree, mul_div_assoc]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Real.rpow_eq_pow]
      _ = RNotes.PartI.Chapter02.S q :=
        (RNotes.PartI.Chapter02.S_eq_of_tendsto
          (RNotes.PartI.Chapter03.RRConvergentBridge.srApprox_tendsto_real_H_div_G
            q hq hq1)).symm
  have hval : ch02SReal q ^ 5 = Real.sqrt (c * c + 1) - c := by
    rw [hS]
    change RNotes.PartI.Chapter02.S RNotes.PartI.Chapter02.Entry_2_4_2.q₀ ^ 5 =
      Real.sqrt (c * c + 1) - c
    rw [RNotes.PartI.Chapter02.Entry_2_4_2.entry_2_4_2_value,
      RNotes.PartI.Chapter02.Entry_2_4_2.value, hc, pow_two]
  simpa only [q, c, RNotes.PartI.Chapter02.Entry_2_4_2.q₀, Complex.ofReal_neg] using
    (And.intro hG (And.intro hden (And.intro hfrac (And.intro hrad hval))))
