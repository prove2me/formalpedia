-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.proposition_2_3_2_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:34:45.994508+00:00
-- url     : https://prove2.me/submissions/abd50b26-333f-49fa-b74b-73d62300b12a

import Definitions.hex_8b.hex_e8.Def_RamanujanLostNotebook_PartI_ch02_ch02A1prime
import Definitions.hex_ed.hex_97.Def_RamanujanLostNotebook_PartI_ch02_ch02FReal
import Definitions.hex_23.hex_49.Def_RamanujanLostNotebook_PartI_ch02_ch02S
import Definitions.hex_8e.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02SReal
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_0f.hex_47.Def_RNotes_PartI_Chapter02_CM24Core
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.proposition_2_3_2_b`

Title: Positive quadratic-root evaluation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Proposition 2.3.2, p. 71.
Follows from: only in part, from `RNotes.PartI.Chapter02.CM24Core.entry_of_K`. Node: S(q)^5 = sqrt(c^2+1) - c, c = (A1'^6 - 11)/2, q = exp(-pi sqrt n). rnote `CM24Core.entry_of_K` (a>0, K a = k gives S(qN a)^5 = radical((k-11)/2), via `signedRRAt`) with `CM24Core.K_eq_P` (K a = P(exp(-pi a)), P q = f(q)^6/(q f(q^5)^6) = A1'^6). Two-lemma assembly, no single theorem of the node's shape. Confidence medium-high.
Difference: rnote theorem is existential: `∃ s, Tendsto (srApprox (qN a)) atTop (nhds s) ∧ s^5 = radical ((k-11)/2)` for `K a = k`, with `radical c = sqrt (c^2+1) - c`; the node states the equation for `ch02SReal`
Difference: parametrisation: rnote `qN a = exp(-pi a)` and `K a = (F a / F (5 a))^6`; the node uses n : ℚ with a = sqrt n and `ch02A1prime n ^ 6`; equality `K (sqrt n) = ch02A1prime n ^ 6` goes through `CM24Core.K_eq_P` and `SpecialValueReduction.P q = f q^6/(q * f (q^5)^6)` with rnote `f x = qPochR (-x) (-x)`
Difference: platform `ch02SReal` (real part of `r * rrH(-q)/rrG(-q)`) versus rnote `S q` (limUnder of `srApprox q`); bridge `RRThetaBridge.S_eq_rrUnit` plus rrG/rrH agreement (unchecked)
Difference: extra conjuncts in the node: `rrG (-q) ≠ 0`, `ch02FReal (...) ≠ 0`, `0 ≤ n`, radicand `≥ 0`
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (n : ℚ) (hn : 0 < n) :
    let A1prime : ℝ := ch02A1prime ((n : ℝ));
    (rrG (((-Real.exp (((-Real.pi) * Real.sqrt ((n : ℝ))))) : ℂ))) ≠ 0 ∧
    (ch02FReal ((-Real.exp ((-5 * (Real.sqrt ((n : ℝ)) * Real.pi)))))) ≠ 0 ∧
    0 ≤ ((n : ℝ)) ∧
    0 ≤ ((((((A1prime ^ 6) - 11) / 2) * (((A1prime ^ 6) - 11) / 2)) + 1)) ∧
    (ch02SReal (Real.exp (((-Real.pi) * Real.sqrt ((n : ℝ))))) ^ 5) =
      (Real.sqrt ((((((A1prime ^ 6) - 11) / 2) * (((A1prime ^ 6) - 11) / 2)) + 1)) - (((A1prime ^ 6) - 11) / 2)) := by
  dsimp only
  let x : ℝ := Real.sqrt (n : ℝ)
  let q : ℝ := Real.exp (-Real.pi * x)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx : 0 < x := Real.sqrt_pos.2 hnR
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hx)
  have hq5 : q^5 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hq5p : 0 < q^5 := pow_pos hq0 _
  have hab : |-q| < 1 := by simpa [abs_of_pos hq0] using hq1
  have hc : ‖-(q : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0] using hq1
  have hfinite (z : ℂ) (m : ℕ) :
      qPoch z z m = RNotes.Upstream.finiteQPochhammer z m := by
    induction m with
    | zero =>
      first | rfl | simp [qPoch, RNotes.Upstream.finiteQPochhammer, RNotesQseries.qPochhammer]
    | succ m ih =>
      change (∏ k ∈ Finset.range (m + 1), (1 - z * z ^ k)) =
        RNotes.Upstream.finiteQPochhammer z m * (1 - z ^ (m + 1))
      rw [Finset.prod_range_succ]
      change qPoch z z m * (1 - z * z ^ m) = _
      rw [ih, pow_succ, mul_comm (z ^ m) z]
  have hG (z : ℂ) : rrG z = RNotes.PartI.Chapter03.G z := by
    unfold rrG RNotes.PartI.Chapter03.G
    apply tsum_congr
    intro m
    rw [hfinite, pow_two]
  have hH (z : ℂ) : rrH z = RNotes.PartI.Chapter03.H z := by
    unfold rrH RNotes.PartI.Chapter03.H
    apply tsum_congr
    intro m
    rw [hfinite, show m^2+m=m*(m+1) by ring]
  have hS : ch02SReal q = RNotes.PartI.Chapter02.S q := by
    have h := RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_ofReal_eq_rrUnit (-q) hab
    rw [Complex.ofReal_neg] at h
    unfold ch02SReal ch02S
    rw [hH, hG, mul_div_assoc, h, ← Complex.ofReal_mul, Complex.ofReal_re,
      RNotes.PartI.Chapter03.RRThetaBridge.S_eq_rrUnit q hq0 hq1]
    rfl
  have hF (y : ℝ) (hy : |y| < 1) :
      ch02FReal y = RNotes.PartI.Chapter02.qPochR y y := by
    have h := RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast y y hy
    change (RNotes.PartI.Chapter02.qPochR y y : ℂ) = eulerF (y : ℂ) at h
    rw [ch02FReal, ← h, Complex.ofReal_re]
  have hf (y : ℝ) (hy : 0 < y) (hy1 : y < 1) :
      ch02FReal (-y) = RNotes.PartI.Chapter02.f y := by
    exact hF (-y) (by simpa [abs_of_pos hy] using hy1)
  have hfn := RNotes.PartI.Chapter02.SpecialValueReduction.f_pos (q^5) hq5p hq5
  have he5 : Real.exp (-5 * (x * Real.pi)) = q^5 := by
    dsimp [q]
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num <;> ring
  have he5' : Real.exp (-5 * Real.pi * x) = q^5 := by
    rw [← he5]
    congr 1
    ring
  have he6 : Real.exp (Real.pi*x/6)^6 = 1/q := by
    dsimp [q]
    rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]
    congr 1
    norm_num <;> ring
  have hA : ch02A1prime (n : ℝ)^6 =
      RNotes.PartI.Chapter02.SpecialValueReduction.P q := by
    unfold ch02A1prime
    change (Real.exp (Real.pi*x/6)*ch02FReal (-q) /
      ch02FReal (-Real.exp (-5*Real.pi*x)))^6 = _
    rw [he5', hf q hq0 hq1, hf (q^5) hq5p hq5]
    unfold RNotes.PartI.Chapter02.SpecialValueReduction.P
    rw [div_pow, mul_pow, he6]
    field_simp [hq0.ne', hfn.ne'] <;> ring
  have hGn : rrG (-(q : ℂ)) ≠ 0 := by
    have h := RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_eq_rrUnitC (-(q : ℂ)) hc
    have hp := RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_pos (-q) hab
    have hcast := RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_cast (-q) hab
    rw [Complex.ofReal_neg] at hcast
    intro hz
    rw [hG] at hz
    rw [hz, div_zero, ← hcast] at h
    exact hp.ne' (by exact_mod_cast h.symm)
  have hD := RNotes.PartI.Chapter02.CM24Core.signedRRAt q hq0 hq1
  unfold RNotes.PartI.Chapter02.SpecialValueReduction.SignedRRAt at hD
  rw [← hA] at hD
  have hp := (RNotes.PartI.Chapter02.RRRealConvergence.srApprox_tendsto_S q hq0 hq1).2
  have hr := RNotes.PartI.Chapter02.SpecialValueReduction.positive_root_of_inv_sub
    ((ch02A1prime (n : ℝ)^6-11)/2)
    (RNotes.PartI.Chapter02.S q ^ 5) (pow_pos hp 5) (by linarith only [hD])
  change rrG (-(q : ℂ)) ≠ 0 ∧
    ch02FReal (-Real.exp (-5*(x*Real.pi))) ≠ 0 ∧
    0 ≤ (n : ℝ) ∧
    0 ≤ ((ch02A1prime (n : ℝ)^6-11)/2)*((ch02A1prime (n : ℝ)^6-11)/2)+1 ∧
    ch02SReal q^5 = Real.sqrt (((ch02A1prime (n : ℝ)^6-11)/2)*
      ((ch02A1prime (n : ℝ)^6-11)/2)+1)-((ch02A1prime (n : ℝ)^6-11)/2)
  refine ⟨hGn, ?_, hnR.le, ?_, ?_⟩
  · rw [he5, hf (q^5) hq5p hq5]
    exact hfn.ne'
  · nlinarith [sq_nonneg ((ch02A1prime (n : ℝ)^6-11)/2)]
  · rw [hS]
    simpa only [pow_two] using hr
