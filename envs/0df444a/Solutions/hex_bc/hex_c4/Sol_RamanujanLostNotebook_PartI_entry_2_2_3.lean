-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_2_2_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:14:15.308504+00:00
-- url     : https://prove2.me/submissions/385657bd-70f6-4708-a5f3-7241b30c71b0

import Definitions.hex_23.hex_49.Def_RamanujanLostNotebook_PartI_ch02_ch02S
import Definitions.hex_8e.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02SReal
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_a6.hex_b4.Def_RNotes_PartI_Chapter02_Entry_2_2_3
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_2_2_3`

Title: Explicit S evaluation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.2.3, p. 63, eq. (2.2.25).
Follows from: rnote theorem `RNotes.PartI.Chapter02.SignedCMPairs.entry_2_2_3_value_of_M57` (conditional on `M57At (cmBase 7)`, value about `RNotes.PartI.Chapter02.Entry_2_2_3.q₀`/`value`); the unconditional `RNotes.PartI.Chapter02.Entry_2_2_3.entry_2_2_3_value` uses `RNotes.PartI.Chapter02.Entry_2_2_3.M57At_axiom`; statement: none (`RNotes/PartI/Chapter02/Statements.lean` holds only source locators).
Difference: rnote does not prove the modular equation `RNotes.PartI.Chapter02.SignedCMPairs.M57At (cmBase 7)`; it is supplied by a declared `axiom` (and the axiom is declared after its use). No axiom-free proof of this node exists in rnote.
Difference: the rnote module wiring looks broken as written (unchecked, lake not run): `SignedCMPairs.lean` has a second import block mid-file that imports `Entry_2_2_3`, which itself imports `SignedCMPairs`, and `Entry_2_2_3.entry_2_2_3_of_M57` is defined by a call to its own name.
Difference: the evaluation point `exp(-π√(7/5))` (rnote `q (7 * cmBase 7)`) and the printed value agree with rnote's `q₀` and `value`.
Difference: platform `ch02SReal q` is the real part of `q^(1/5) * rrH (-q) / rrG (-q)` (series quotient, real fifth root); rnote `RNotes.PartI.Chapter02.S q` is the `limUnder` of the continued-fraction approximants `srApprox q`. Link: `RNotes.PartI.Chapter03.RRThetaBridge.S_eq_rrUnit` (`S q = q^(1/5) * rrUnitR (-q)`) and `RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_ofReal_eq_rrUnit`, plus agreement of platform `rrG`/`rrH` (`q ^ (n ^ 2)`, `qPoch q q n`) with rnote
`RNotes.PartI.Chapter03.G`/`H` (`q ^ (n * n)`, `RNotes.Upstream.finiteQPochhammer q n`), unchecked.
Difference: extra conjunct `rrG (-q₀) ≠ 0`, not in the rnote statement; rnote has `RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk` for its own `G`.
Difference: the node writes `Real.rpow x (1 / 5)` where rnote writes `x ^ ((1 : ℝ) / 5)` (same function).
Difference: extra elementary conjuncts (nonnegativity of the radicands, `0 ≤ 7 / 5`).
Note: the rnote module `RNotes.PartI.Chapter02.Entry_2_2_3` (or a module it imports) does not compile at the pinned toolchain, so it is not imported here; the stub compiles on its own. Import it once it builds.
-/
namespace RamanujanLostNotebook.PartI

open scoped BigOperators

private theorem p2m23_qPoch_self (q : ℂ) (n : ℕ) :
    qPoch q q n = RNotes.Upstream.finiteQPochhammer q n := by
  induction n with
  | zero =>
      simp [qPoch, RNotes.Upstream.finiteQPochhammer]
  | succ n ih =>
      change (∏ k ∈ Finset.range (n + 1), (1 - q * q ^ k)) =
        RNotesQseries.qPochhammer q (n + 1)
      rw [Finset.prod_range_succ, RNotesQseries.qPochhammer_succ]
      change qPoch q q n * (1 - q * q ^ n) =
        RNotes.Upstream.finiteQPochhammer q n * (1 - q ^ (n + 1))
      rw [ih, pow_succ']

private theorem p2m23_rrG_eq (q : ℂ) : rrG q = RNotes.PartI.Chapter03.G q := by
  unfold rrG RNotes.PartI.Chapter03.G
  apply tsum_congr
  intro n
  simp only [p2m23_qPoch_self, pow_two]

private theorem p2m23_rrH_eq (q : ℂ) : rrH q = RNotes.PartI.Chapter03.H q := by
  unfold rrH RNotes.PartI.Chapter03.H
  apply tsum_congr
  intro n
  simp only [p2m23_qPoch_self, pow_two, Nat.mul_add, Nat.mul_one]

private theorem p2m23_S_eq (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ch02SReal x = RNotes.PartI.Chapter02.S x := by
  have habs : |-x| < 1 := by
    simpa [abs_of_pos hx0] using hx1
  have h := RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_ofReal_eq_rrUnit (-x) habs
  rw [Complex.ofReal_neg] at h
  unfold ch02SReal ch02S
  rw [p2m23_rrH_eq, p2m23_rrG_eq, mul_div_assoc, h, ← Complex.ofReal_mul,
    Complex.ofReal_re,
    RNotes.PartI.Chapter03.RRThetaBridge.S_eq_rrUnit x hx0 hx1]
  simp only [Real.rpow_eq_pow]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
theorem solution  :
    (rrG (((-Real.exp (((-Real.pi) * Real.sqrt ((7 / 5))))) : ℂ))) ≠ 0 ∧
    0 ≤ (7 / 5 : ℝ) ∧
    0 ≤ ((35 * (5 + (2 * Real.sqrt (5))))) ∧
    0 ≤ ((((-5 * Real.sqrt (5)) - 7) + Real.sqrt ((35 * (5 + (2 * Real.sqrt (5))))))) ∧
    ch02SReal (Real.exp (((-Real.pi) * Real.sqrt ((7 / 5))))) =
      Real.rpow ((((-5 * Real.sqrt (5)) - 7) + Real.sqrt ((35 * (5 + (2 * Real.sqrt (5))))))) ((1 / 5)) := by
  let x : ℝ := Real.exp (-Real.pi * Real.sqrt (7 / 5))
  let d : ℝ := Real.sqrt (35 * (5 + 2 * Real.sqrt 5))
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := by
    dsimp only [x]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos)
        (Real.sqrt_pos.2 (by norm_num)))
  have hnorm : ‖-(x : ℂ)‖ < 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    exact hx1
  have hG : rrG (-(x : ℂ)) ≠ 0 := by
    rw [p2m23_rrG_eq]
    exact RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk _ hnorm
  have hrad : 0 ≤ 35 * (5 + 2 * Real.sqrt (5 : ℝ)) := by
    positivity
  have hd2 : d ^ 2 = (5 * Real.sqrt (5 : ℝ) + 7) ^ 2 + 1 := by
    dsimp only [d]
    rw [Real.sq_sqrt hrad]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hbase : 0 ≤ -5 * Real.sqrt (5 : ℝ) - 7 + d := by
    by_contra! hh
    have hm : 0 ≤ (5 * Real.sqrt (5 : ℝ) + 7 - d) *
        (5 * Real.sqrt (5 : ℝ) + 7 + d) :=
      mul_nonneg (by linarith only [hh]) (by positivity)
    nlinarith only [hd2, hm]
  have hval : ch02SReal x =
      Real.rpow (-5 * Real.sqrt (5 : ℝ) - 7 + d) (1 / 5) := by
    rw [p2m23_S_eq x hx0 hx1]
    exact RNotes.PartI.Chapter02.Entry_2_2_3.entry_2_2_3_value
  refine ⟨?_, by norm_num, hrad, hbase, hval⟩
  simpa only [x, Complex.ofReal_neg] using hG
