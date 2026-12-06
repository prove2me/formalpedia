-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_2_2_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:14:19.908542+00:00
-- url     : https://prove2.me/submissions/d82676b9-c68f-4267-be8d-a2e06c4ae6ea

import Definitions.hex_23.hex_49.Def_RamanujanLostNotebook_PartI_ch02_ch02S
import Definitions.hex_8e.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02SReal
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_99.hex_3f.Def_RNotes_PartI_Chapter02_Entry_2_2_5
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_2_2_5`

Title: Explicit S evaluation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.2.5, p. 65, eq. (2.2.32).
Follows from: rnote theorem `RNotes.PartI.Chapter02.SignedCMPairs.entry_2_2_5_value_of_M35` (conditional on `M35At (cmBase 3)`; its proof yields `S (q (3 * cmBase 3)) = ((-5√5 - 3)/4 + √(30(5 + √5))/4)^(1/5)`), not the module's own `RNotes.PartI.Chapter02.Entry_2_2_5.entry_2_2_5_value`; statement: none (`RNotes/PartI/Chapter02/Statements.lean` holds only source locators).
Difference: rnote `Entry_2_2_5.q₀ = exp(-π√(3/5))` matches the node, but `Entry_2_2_5.value = ((√5 - 1)/2) * (3 - √5)^(1/5)` does NOT match the node's `((-5√5 - 3 + √(30(5 + √5)))/4)^(1/5)`; `SignedCMPairs.entry_2_2_5_value_of_M35` is stated against that `value`, so as written it is inconsistent with its own proof. The rnote entry does not prove this node as written.
Difference: the modular equation `RNotes.PartI.Chapter02.SignedCMPairs.M35At (cmBase 3)` is only supplied by the axiom `RNotes.PartI.Chapter02.Entry_2_2_5.M35At_axiom` (declared after use); no axiom-free proof in rnote.
Difference: the rnote module wiring looks broken as written (unchecked): mid-file import block in `SignedCMPairs.lean` with a circular import of `Entry_2_2_5`.
Difference: platform `ch02SReal q` is the real part of `q^(1/5) * rrH (-q) / rrG (-q)` (series quotient, real fifth root); rnote `RNotes.PartI.Chapter02.S q` is the `limUnder` of the continued-fraction approximants `srApprox q`. Link: `RNotes.PartI.Chapter03.RRThetaBridge.S_eq_rrUnit` (`S q = q^(1/5) * rrUnitR (-q)`) and `RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_ofReal_eq_rrUnit`, plus agreement of platform `rrG`/`rrH` (`q ^ (n ^ 2)`, `qPoch q q n`) with rnote
`RNotes.PartI.Chapter03.G`/`H` (`q ^ (n * n)`, `RNotes.Upstream.finiteQPochhammer q n`), unchecked.
Difference: extra conjunct `rrG (-q₀) ≠ 0`, not in the rnote statement; rnote has `RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk` for its own `G`.
Difference: the node writes `Real.rpow x (1 / 5)` where rnote writes `x ^ ((1 : ℝ) / 5)` (same function).
Difference: extra elementary conjuncts (`0 ≤ 3 / 5`, nonnegativity of radicand and base).
Note: the rnote module `RNotes.PartI.Chapter02.Entry_2_2_5` (or a module it imports) does not compile at the pinned toolchain, so it is not imported here; the stub compiles on its own. Import it once it builds.
-/
namespace RamanujanLostNotebook.PartI

private theorem entry225_poch_agree (q : ℂ) (n : ℕ) :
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

private theorem entry225_G_agree (q : ℂ) :
    rrG q = RNotes.PartI.Chapter03.G q := by
  unfold rrG RNotes.PartI.Chapter03.G
  apply tsum_congr
  intro n
  rw [entry225_poch_agree, pow_two]

private theorem entry225_H_agree (q : ℂ) :
    rrH q = RNotes.PartI.Chapter03.H q := by
  unfold rrH RNotes.PartI.Chapter03.H
  apply tsum_congr
  intro n
  rw [entry225_poch_agree, show n ^ 2 + n = n * (n + 1) by ring]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  :
    (rrG (((-Real.exp (((-Real.pi) * Real.sqrt ((3 / 5))))) : ℂ))) ≠ 0 ∧
    0 ≤ (3 / 5 : ℝ) ∧
    0 ≤ ((30 * (5 + Real.sqrt (5)))) ∧
    0 ≤ (((((-5 * Real.sqrt (5)) - 3) + Real.sqrt ((30 * (5 + Real.sqrt (5))))) / 4)) ∧
    ch02SReal (Real.exp (((-Real.pi) * Real.sqrt ((3 / 5))))) =
      Real.rpow (((((-5 * Real.sqrt (5)) - 3) + Real.sqrt ((30 * (5 + Real.sqrt (5))))) / 4)) ((1 / 5)) := by
  let q : ℝ := RNotes.PartI.Chapter02.Entry_2_2_5.q₀
  have hq : 0 < q := by
    change 0 < Real.exp (-Real.pi * Real.sqrt (3 / 5))
    exact Real.exp_pos _
  have hq1 : q < 1 := by
    change Real.exp (-Real.pi * Real.sqrt (3 / 5)) < 1
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos)
      (Real.sqrt_pos.2 (by norm_num))
  have hdisk : ‖(-(q : ℂ))‖ < 1 := by
    simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] using hq1
  have hG : rrG (-(q : ℂ)) ≠ 0 := by
    rw [entry225_G_agree]
    exact RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk _ hdisk
  have hfrac : 0 ≤ (3 / 5 : ℝ) := by norm_num
  have hrad : 0 ≤ (30 * (5 + Real.sqrt 5) : ℝ) := by positivity
  have hs5 : (Real.sqrt (5 : ℝ)) ^ 2 = 5 :=
    Real.sq_sqrt (by norm_num)
  let d : ℝ := Real.sqrt (30 * (5 + Real.sqrt 5))
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = (5 * Real.sqrt (5 : ℝ) + 3) ^ 2 + 16 := by
    dsimp only [d]
    rw [Real.sq_sqrt hrad]
    nlinarith only [hs5]
  have hnum : 0 ≤ -5 * Real.sqrt (5 : ℝ) - 3 + d := by
    by_contra! hh
    have hminus : 0 ≤ 5 * Real.sqrt (5 : ℝ) + 3 - d := by
      linarith only [hh]
    have hplus : 0 ≤ 5 * Real.sqrt (5 : ℝ) + 3 + d :=
      add_nonneg (by positivity) hd0
    have hm := mul_nonneg hminus hplus
    nlinarith only [hd2, hm]
  have houter : 0 ≤
      ((-5 * Real.sqrt 5 - 3 + Real.sqrt (30 * (5 + Real.sqrt 5))) / 4 : ℝ) :=
    div_nonneg hnum (by norm_num)
  have hS : ch02SReal q = RNotes.PartI.Chapter02.Entry_2_2_5.value := by
    calc
      ch02SReal q =
          q ^ ((1 : ℝ) / 5) *
            (RNotes.PartI.Chapter03.H (-(q : ℂ)) /
              RNotes.PartI.Chapter03.G (-(q : ℂ))).re := by
        unfold ch02SReal ch02S
        rw [entry225_H_agree, entry225_G_agree, mul_div_assoc]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Real.rpow_eq_pow]
      _ = RNotes.PartI.Chapter02.S q :=
        (RNotes.PartI.Chapter02.S_eq_of_tendsto
          (RNotes.PartI.Chapter03.RRConvergentBridge.srApprox_tendsto_real_H_div_G
            q hq hq1)).symm
      _ = RNotes.PartI.Chapter02.Entry_2_2_5.value :=
        RNotes.PartI.Chapter02.Entry_2_2_5.entry_2_2_5_value
  simpa only [q, RNotes.PartI.Chapter02.Entry_2_2_5.q₀,
    RNotes.PartI.Chapter02.Entry_2_2_5.value, Complex.ofReal_neg, Real.rpow_eq_pow] using
    (And.intro hG (And.intro hfrac (And.intro hrad (And.intro houter hS))))
