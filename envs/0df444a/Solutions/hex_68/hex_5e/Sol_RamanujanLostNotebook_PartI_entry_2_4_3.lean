-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_2_4_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:16:55.624224+00:00
-- url     : https://prove2.me/submissions/d17361d7-ae74-4bc9-a875-e5ef892c27df

import Definitions.hex_23.hex_49.Def_RamanujanLostNotebook_PartI_ch02_ch02S
import Definitions.hex_8e.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02SReal
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_6b.hex_93.Def_RNotes_PartI_Chapter02_Entry_2_4_3
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_2_4_3`

Title: Fifth power at exp(-pi*sqrt(11/5)).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.4.3, p. 73.
Follows from: rnote theorem `RNotes.PartI.Chapter02.Entry_2_4_3.entry_2_4_3_value` (`S q₀ ^ 5 = value`; uses `Entry_2_4_3.K11_value`); statement: none (`RNotes/PartI/Chapter02/Statements.lean` holds only source locators).
Difference: platform `ch02SReal q` is the real part of `q^(1/5) * rrH (-q) / rrG (-q)` (series quotient, real fifth root); rnote `RNotes.PartI.Chapter02.S q` is the `limUnder` of the continued-fraction approximants `srApprox q`. Link: `RNotes.PartI.Chapter03.RRThetaBridge.S_eq_rrUnit` (`S q = q^(1/5) * rrUnitR (-q)`) and `RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_ofReal_eq_rrUnit`, plus agreement of platform `rrG`/`rrH` (`q ^ (n ^ 2)`, `qPoch q q n`) with rnote
`RNotes.PartI.Chapter03.G`/`H` (`q ^ (n * n)`, `RNotes.Upstream.finiteQPochhammer q n`), unchecked.
Difference: extra conjunct `rrG (-q₀) ≠ 0`, not in the rnote statement; rnote has `RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk` for its own `G`.
Difference: rnote names `A1sq` and `c = (A1sq ^ 3 - 11)/2`; the node inlines them and writes `c * c` for `c ^ 2`.
Difference: extra elementary conjuncts: the denominator `√(9√5 + 27) - √(9√5 + 19) ≠ 0`, `0 ≤ 11 / 5`, nonnegativity of the four inner radicands and of `c * c + 1`.
Note: the rnote module `RNotes.PartI.Chapter02.Entry_2_4_3` (or a module it imports) does not compile at the pinned toolchain, so it is not imported here; the stub compiles on its own. Import it once it builds.
-/
namespace RamanujanLostNotebook.PartI

private theorem entry243_poch_agree (q : ℂ) (n : ℕ) :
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

private theorem entry243_G_agree (q : ℂ) :
    rrG q = RNotes.PartI.Chapter03.G q := by
  unfold rrG RNotes.PartI.Chapter03.G
  apply tsum_congr
  intro n
  rw [entry243_poch_agree, pow_two]

private theorem entry243_H_agree (q : ℂ) :
    rrH q = RNotes.PartI.Chapter03.H q := by
  unfold rrH RNotes.PartI.Chapter03.H
  apply tsum_congr
  intro n
  rw [entry243_poch_agree, show n ^ 2 + n = n * (n + 1) by ring]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  :
    (rrG (((-Real.exp (((-Real.pi) * Real.sqrt ((11 / 5))))) : ℂ))) ≠ 0 ∧
    ((Real.sqrt (((9 * Real.sqrt (5)) + 27)) - Real.sqrt (((9 * Real.sqrt (5)) + 19)))) ≠ 0 ∧
    0 ≤ (11 / 5 : ℝ) ∧
    0 ≤ (((3 * Real.sqrt (5)) + 7)) ∧
    0 ≤ (((3 * Real.sqrt (5)) - 1)) ∧
    0 ≤ (((9 * Real.sqrt (5)) + 27)) ∧
    0 ≤ (((9 * Real.sqrt (5)) + 19)) ∧
    0 ≤ (((((((((Real.sqrt (((3 * Real.sqrt (5)) + 7)) - Real.sqrt (((3 * Real.sqrt (5)) - 1))) / (Real.sqrt (((9 * Real.sqrt (5)) + 27)) - Real.sqrt (((9 * Real.sqrt (5)) + 19)))) * Real.sqrt (5)) ^ 3) - 11) / 2) * ((((((Real.sqrt (((3 * Real.sqrt (5)) + 7)) - Real.sqrt (((3 * Real.sqrt (5)) - 1))) / (Real.sqrt (((9 * Real.sqrt (5)) + 27)) - Real.sqrt (((9 * Real.sqrt (5)) + 19)))) * Real.sqrt (5)) ^ 3) - 11) / 2)) + 1)) ∧
    (ch02SReal (Real.exp (((-Real.pi) * Real.sqrt ((11 / 5))))) ^ 5) =
      (Real.sqrt (((((((((Real.sqrt (((3 * Real.sqrt (5)) + 7)) - Real.sqrt (((3 * Real.sqrt (5)) - 1))) / (Real.sqrt (((9 * Real.sqrt (5)) + 27)) - Real.sqrt (((9 * Real.sqrt (5)) + 19)))) * Real.sqrt (5)) ^ 3) - 11) / 2) * ((((((Real.sqrt (((3 * Real.sqrt (5)) + 7)) - Real.sqrt (((3 * Real.sqrt (5)) - 1))) / (Real.sqrt (((9 * Real.sqrt (5)) + 27)) - Real.sqrt (((9 * Real.sqrt (5)) + 19)))) * Real.sqrt (5)) ^ 3) - 11) / 2)) + 1)) - ((((((Real.sqrt (((3 * Real.sqrt
          (5)) + 7)) - Real.sqrt (((3 * Real.sqrt (5)) - 1))) / (Real.sqrt (((9 * Real.sqrt (5)) + 27)) - Real.sqrt (((9 * Real.sqrt (5)) + 19)))) * Real.sqrt (5)) ^ 3) - 11) / 2)) := by
  let q : ℝ := RNotes.PartI.Chapter02.Entry_2_4_3.q₀
  let c : ℝ := RNotes.PartI.Chapter02.Entry_2_4_3.c
  have hq : 0 < q := by
    change 0 < Real.exp (-Real.pi * Real.sqrt (11 / 5))
    exact Real.exp_pos _
  have hq1 : q < 1 := by
    change Real.exp (-Real.pi * Real.sqrt (11 / 5)) < 1
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos)
      (Real.sqrt_pos.2 (by norm_num))
  have hdisk : ‖(-(q : ℂ))‖ < 1 := by
    simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] using hq1
  have hG : rrG (-(q : ℂ)) ≠ 0 := by
    rw [entry243_G_agree]
    exact RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk _ hdisk
  have hs : 1 < Real.sqrt (5 : ℝ) := by
    by_contra! h
    have hm := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 1 + Real.sqrt (5 : ℝ) by positivity)
    nlinarith only [hm, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have h7 : 0 ≤ 3 * Real.sqrt (5 : ℝ) + 7 := by positivity
  have hsub : 0 ≤ 3 * Real.sqrt (5 : ℝ) - 1 := by linarith only [hs]
  have h27 : 0 ≤ 9 * Real.sqrt (5 : ℝ) + 27 := by positivity
  have h19 : 0 ≤ 9 * Real.sqrt (5 : ℝ) + 19 := by positivity
  have hden : Real.sqrt (9 * Real.sqrt (5 : ℝ) + 27) -
      Real.sqrt (9 * Real.sqrt (5 : ℝ) + 19) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have he2 := congrArg (fun x : ℝ => x ^ 2) he
    change (Real.sqrt (9 * Real.sqrt (5 : ℝ) + 27)) ^ 2 =
      (Real.sqrt (9 * Real.sqrt (5 : ℝ) + 19)) ^ 2 at he2
    rw [Real.sq_sqrt h27, Real.sq_sqrt h19] at he2
    linarith only [he2]
  have hrad : 0 ≤ c * c + 1 :=
    add_nonneg (mul_self_nonneg c) zero_le_one
  have hS : ch02SReal q = RNotes.PartI.Chapter02.S q := by
    calc
      ch02SReal q =
          q ^ ((1 : ℝ) / 5) *
            (RNotes.PartI.Chapter03.H (-(q : ℂ)) /
              RNotes.PartI.Chapter03.G (-(q : ℂ))).re := by
        unfold ch02SReal ch02S
        rw [entry243_H_agree, entry243_G_agree, mul_div_assoc]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Real.rpow_eq_pow]
      _ = RNotes.PartI.Chapter02.S q :=
        (RNotes.PartI.Chapter02.S_eq_of_tendsto
          (RNotes.PartI.Chapter03.RRConvergentBridge.srApprox_tendsto_real_H_div_G
            q hq hq1)).symm
  have hvalue : ch02SReal q ^ 5 = RNotes.PartI.Chapter02.Entry_2_4_3.value := by
    rw [hS]
    exact RNotes.PartI.Chapter02.Entry_2_4_3.entry_2_4_3_value
  have hresult : ch02SReal q ^ 5 = Real.sqrt (c * c + 1) - c := by
    simpa only [RNotes.PartI.Chapter02.Entry_2_4_3.value, c, pow_two] using hvalue
  have h11 : 0 ≤ (11 / 5 : ℝ) := by norm_num
  simpa only [q, c, RNotes.PartI.Chapter02.Entry_2_4_3.q₀,
    RNotes.PartI.Chapter02.Entry_2_4_3.c, RNotes.PartI.Chapter02.Entry_2_4_3.A1sq,
    Complex.ofReal_neg] using
    (And.intro hG (And.intro hden (And.intro h11 (And.intro h7
      (And.intro hsub (And.intro h27 (And.intro h19 (And.intro hrad hresult))))))))
