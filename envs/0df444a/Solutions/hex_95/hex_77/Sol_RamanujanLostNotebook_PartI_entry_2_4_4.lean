-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_2_4_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:16:58.062495+00:00
-- url     : https://prove2.me/submissions/98baf86c-258a-4091-abd4-15a35685d355

import Definitions.hex_23.hex_49.Def_RamanujanLostNotebook_PartI_ch02_ch02S
import Definitions.hex_8e.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02SReal
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_eb.hex_52.Def_RNotes_PartI_Chapter02_Entry_2_4_4
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_2_4_4`

Title: Fifth power at exp(-pi*sqrt(13/5)).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.4.4, p. 74.
Follows from: rnote theorem `RNotes.PartI.Chapter02.Entry_2_4_4.entry_2_4_4_value` (`S q₀ ^ 5 = value`; uses `Entry_2_4_4.K13_value`); statement: none (`RNotes/PartI/Chapter02/Statements.lean` holds only source locators).
Difference: platform `ch02SReal q` is the real part of `q^(1/5) * rrH (-q) / rrG (-q)` (series quotient, real fifth root); rnote `RNotes.PartI.Chapter02.S q` is the `limUnder` of the continued-fraction approximants `srApprox q`. Link: `RNotes.PartI.Chapter03.RRThetaBridge.S_eq_rrUnit` (`S q = q^(1/5) * rrUnitR (-q)`) and `RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_ofReal_eq_rrUnit`, plus agreement of platform `rrG`/`rrH` (`q ^ (n ^ 2)`, `qPoch q q n`) with rnote
`RNotes.PartI.Chapter03.G`/`H` (`q ^ (n * n)`, `RNotes.Upstream.finiteQPochhammer q n`), unchecked.
Difference: extra conjunct `rrG (-q₀) ≠ 0`, not in the rnote statement; rnote has `RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk` for its own `G`.
Difference: rnote `A1sq = X / Y * (√5 / 2)`; the node writes `(X / Y * √5) / 2` (ring), inlines `c = (A1sq ^ 3 - 11)/2` and writes `c * c` for `c ^ 2`.
Difference: extra elementary conjuncts: the denominator `√(√65 + 9) - √(√65 + 7) ≠ 0`, `0 ≤ 13 / 5`, nonnegativity of the inner radicands and of `c * c + 1`.
Note: the rnote module `RNotes.PartI.Chapter02.Entry_2_4_4` (or a module it imports) does not compile at the pinned toolchain, so it is not imported here; the stub compiles on its own. Import it once it builds.
-/
namespace RamanujanLostNotebook.PartI

open scoped BigOperators

private theorem entry244_poch_agree (q : ℂ) (n : ℕ) :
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

private theorem entry244_G_agree (q : ℂ) :
    rrG q = RNotes.PartI.Chapter03.G q := by
  unfold rrG RNotes.PartI.Chapter03.G
  apply tsum_congr
  intro n
  rw [entry244_poch_agree, pow_two]

private theorem entry244_H_agree (q : ℂ) :
    rrH q = RNotes.PartI.Chapter03.H q := by
  unfold rrH RNotes.PartI.Chapter03.H
  apply tsum_congr
  intro n
  rw [entry244_poch_agree, show n ^ 2 + n = n * (n + 1) by ring]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
theorem solution  :
    (rrG (((-Real.exp (((-Real.pi) * Real.sqrt ((13 / 5))))) : ℂ))) ≠ 0 ∧
    ((Real.sqrt ((Real.sqrt (65) + 9)) - Real.sqrt ((Real.sqrt (65) + 7)))) ≠ 0 ∧
    0 ≤ (13 / 5 : ℝ) ∧
    0 ≤ ((Real.sqrt (65) + 7)) ∧
    0 ≤ ((Real.sqrt (65) - 1)) ∧
    0 ≤ ((Real.sqrt (65) + 9)) ∧
    0 ≤ ((((((((((Real.sqrt ((Real.sqrt (65) + 7)) - Real.sqrt ((Real.sqrt (65) - 1))) / (Real.sqrt ((Real.sqrt (65) + 9)) - Real.sqrt ((Real.sqrt (65) + 7)))) * Real.sqrt (5)) / 2) ^ 3) - 11) / 2) * (((((((Real.sqrt ((Real.sqrt (65) + 7)) - Real.sqrt ((Real.sqrt (65) - 1))) / (Real.sqrt ((Real.sqrt (65) + 9)) - Real.sqrt ((Real.sqrt (65) + 7)))) * Real.sqrt (5)) / 2) ^ 3) - 11) / 2)) + 1)) ∧
    (ch02SReal (Real.exp (((-Real.pi) * Real.sqrt ((13 / 5))))) ^ 5) =
      (Real.sqrt ((((((((((Real.sqrt ((Real.sqrt (65) + 7)) - Real.sqrt ((Real.sqrt (65) - 1))) / (Real.sqrt ((Real.sqrt (65) + 9)) - Real.sqrt ((Real.sqrt (65) + 7)))) * Real.sqrt (5)) / 2) ^ 3) - 11) / 2) * (((((((Real.sqrt ((Real.sqrt (65) + 7)) - Real.sqrt ((Real.sqrt (65) - 1))) / (Real.sqrt ((Real.sqrt (65) + 9)) - Real.sqrt ((Real.sqrt (65) + 7)))) * Real.sqrt (5)) / 2) ^ 3) - 11) / 2)) + 1)) - (((((((Real.sqrt ((Real.sqrt (65) + 7)) - Real.sqrt ((Real.sqrt
          (65) - 1))) / (Real.sqrt ((Real.sqrt (65) + 9)) - Real.sqrt ((Real.sqrt (65) + 7)))) * Real.sqrt (5)) / 2) ^ 3) - 11) / 2)) := by
  let q : ℝ := RNotes.PartI.Chapter02.Entry_2_4_4.q₀
  let c : ℝ := (((Real.sqrt (Real.sqrt 65 + 7) -
      Real.sqrt (Real.sqrt 65 - 1)) /
      (Real.sqrt (Real.sqrt 65 + 9) - Real.sqrt (Real.sqrt 65 + 7)) *
      Real.sqrt 5 / 2) ^ 3 - 11) / 2
  have hq : 0 < q := by
    change 0 < Real.exp (-Real.pi * Real.sqrt (13 / 5))
    exact Real.exp_pos _
  have hq1 : q < 1 := by
    change Real.exp (-Real.pi * Real.sqrt (13 / 5)) < 1
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos)
      (Real.sqrt_pos.2 (by norm_num))
  have hdisk : ‖(-(q : ℂ))‖ < 1 := by
    simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] using hq1
  have hG : rrG (-(q : ℂ)) ≠ 0 := by
    rw [entry244_G_agree]
    exact RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk _ hdisk
  have h65 : 1 < Real.sqrt (65 : ℝ) := by
    by_contra! h
    have hm := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 1 + Real.sqrt (65 : ℝ) by positivity)
    nlinarith only [hm, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 65)]
  have h7 : 0 ≤ Real.sqrt (65 : ℝ) + 7 := by positivity
  have hsub : 0 ≤ Real.sqrt (65 : ℝ) - 1 := by linarith only [h65]
  have h9 : 0 ≤ Real.sqrt (65 : ℝ) + 9 := by positivity
  have hden : Real.sqrt (Real.sqrt (65 : ℝ) + 9) -
      Real.sqrt (Real.sqrt (65 : ℝ) + 7) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have he2 := congrArg (fun x : ℝ => x ^ 2) he
    change (Real.sqrt (Real.sqrt (65 : ℝ) + 9)) ^ 2 =
      (Real.sqrt (Real.sqrt (65 : ℝ) + 7)) ^ 2 at he2
    rw [Real.sq_sqrt h9, Real.sq_sqrt h7] at he2
    linarith only [he2]
  have hfrac : 0 ≤ (13 / 5 : ℝ) := by norm_num
  have hrad : 0 ≤ c * c + 1 :=
    add_nonneg (mul_self_nonneg c) zero_le_one
  have hc : RNotes.PartI.Chapter02.Entry_2_4_4.c = c := by
    unfold RNotes.PartI.Chapter02.Entry_2_4_4.c
      RNotes.PartI.Chapter02.Entry_2_4_4.A1sq
    dsimp only [c]
    ring
  have hS : ch02SReal q = RNotes.PartI.Chapter02.S q := by
    calc
      ch02SReal q =
          q ^ ((1 : ℝ) / 5) *
            (RNotes.PartI.Chapter03.H (-(q : ℂ)) /
              RNotes.PartI.Chapter03.G (-(q : ℂ))).re := by
        unfold ch02SReal ch02S
        rw [entry244_H_agree, entry244_G_agree, mul_div_assoc]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Real.rpow_eq_pow]
      _ = RNotes.PartI.Chapter02.S q :=
        (RNotes.PartI.Chapter02.S_eq_of_tendsto
          (RNotes.PartI.Chapter03.RRConvergentBridge.srApprox_tendsto_real_H_div_G
            q hq hq1)).symm
  have hval : ch02SReal q ^ 5 = Real.sqrt (c * c + 1) - c := by
    rw [hS]
    change RNotes.PartI.Chapter02.S RNotes.PartI.Chapter02.Entry_2_4_4.q₀ ^ 5 =
      Real.sqrt (c * c + 1) - c
    rw [RNotes.PartI.Chapter02.Entry_2_4_4.entry_2_4_4_value,
      RNotes.PartI.Chapter02.Entry_2_4_4.value, hc, pow_two]
  simpa only [q, c, RNotes.PartI.Chapter02.Entry_2_4_4.q₀, Complex.ofReal_neg] using
    (And.intro hG (And.intro hden (And.intro hfrac (And.intro h7
      (And.intro hsub (And.intro h9 (And.intro hrad hval)))))))
