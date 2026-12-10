-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.proposition_2_3_1_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:34:37.344171+00:00
-- url     : https://prove2.me/submissions/4783316f-9cfd-449d-99a4-1e77654352a3

import Definitions.hex_15.hex_3d.Def_RamanujanLostNotebook_PartI_ch02_ch02A
import Definitions.hex_ed.hex_97.Def_RamanujanLostNotebook_PartI_ch02_ch02FReal
import Definitions.hex_dc.hex_4b.Def_RamanujanLostNotebook_PartI_ch02_ch02R
import Definitions.hex_33.hex_1a.Def_RamanujanLostNotebook_PartI_ch02_ch02RReal
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_4d.hex_bb.Def_RNotes_PartI_Chapter02_T2Analytic
import Mathlib
import Definitions.hex_db.hex_2f.Def_RNotes_PartI_Chapter03_RRRealQuinticConsequences

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.proposition_2_3_1_a`

Title: Positive quadratic-root evaluation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Proposition 2.3.1, p. 69.
Follows from: only in part, from `RNotes.PartI.Chapter02.T2Analytic.first_power`. Node (n rational, q = exp(-2 pi sqrt n)): R(q) = sqrt(((A+1)/2)^2+1) - (A+1)/2. rnote `T2Analytic.first_power` gives P r = 1/R(r^5) - 1 - R(r^5) with P r = E r/(r E(r^25)) (P r = A(n) for r = exp(-2 pi sqrt n / 5)); the radical form follows by `RRRealQuinticConsequences.radical_inverse` (2t = 1/x - x). No single rnote theorem has the node's shape. Confidence medium-high.
Difference: rnote gives the reciprocal relation `P r = 1 / R (r^5) - 1 - R (r^5)` for real 0<r<1, not the solved radical form `R = sqrt (((A+1)/2)^2 + 1) - (A+1)/2`; the solution step is `RNotes.PartI.Chapter03.RRRealQuinticConsequences.radical_inverse` (hypotheses 0<x, 2t = 1/x - x)
Difference: node parametrises by n : ℚ, 0<n with q = exp (-2 pi sqrt n), r = q^(1/5) = exp(-2 pi sqrt n / 5); rnote is stated for real r in (0,1); instantiate r = exp(-2 pi sqrt n / 5)
Difference: node `ch02A n = exp(2 pi sqrt n / 5) * ch02FReal(exp(-2 pi sqrt n/5)) / ch02FReal(exp(-10 pi sqrt n))` versus rnote `P r = E r / (r * E (r^25))` with `E x = qPochR x x` (name-only after `exp(2 pi sqrt n/5) = r^(-1)`)
Difference: platform `ch02RReal q` is the real part of `q^(1/5) * rrH q / rrG q` (tsum series); rnote `R q` is the limUnder of `rrApprox q`; link `RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit` and rrG/rrH agreement (unchecked)
Difference: extra conjuncts in the node: `rrG q ≠ 0`, `ch02FReal(...) ≠ 0`, `0 ≤ n`, radicand `≥ 0`; exponent `^ 1` is vacuous
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (n : ℚ) (hn : 0 < n) :
    let A : ℝ := ch02A ((n : ℝ));
    (rrG ((Real.exp (((-2 * Real.pi) * Real.sqrt ((n : ℝ)))) : ℂ))) ≠ 0 ∧
    (ch02FReal (Real.exp ((-10 * (Real.sqrt ((n : ℝ)) * Real.pi))))) ≠ 0 ∧
    0 ≤ ((n : ℝ)) ∧
    0 ≤ ((((((A ^ 1) + 1) / 2) * (((A ^ 1) + 1) / 2)) + 1)) ∧
    (ch02RReal (Real.exp (((-2 * Real.pi) * Real.sqrt ((n : ℝ))))) ^ 1) =
      (Real.sqrt ((((((A ^ 1) + 1) / 2) * (((A ^ 1) + 1) / 2)) + 1)) - (((A ^ 1) + 1) / 2)) := by
  let t : ℝ := -2 * Real.pi * Real.sqrt (n : ℝ)
  let r : ℝ := Real.exp (t / 5)
  let x : ℝ := Real.exp t
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht : t < 0 := by
    dsimp [t]
    have hs := Real.sqrt_pos.2 hnR
    nlinarith [mul_pos Real.pi_pos hs]
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr ht
  have hr5 : r ^ 5 = x := by
    dsimp [r, x]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hr25 : r ^ 25 = Real.exp (-10 * (Real.sqrt (n : ℝ) * Real.pi)) := by
    dsimp [r, t]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hfinite (z : ℂ) (j : ℕ) :
      qPoch z z j = RNotes.Upstream.finiteQPochhammer z j := by
    change qPoch z z j = RNotesQseries.qPochhammer z j
    induction j with
    | zero =>
      change qPoch z z 0 = 1
      simp [qPoch]
    | succ j ih =>
      change qPoch z z (j+1) =
        RNotesQseries.qPochhammer z j * (1-z^(j+1))
      rw [← ih]
      simp only [qPoch, Finset.prod_range_succ, pow_succ']
  have hG (z : ℂ) : rrG z = RNotes.PartI.Chapter03.G z := by
    unfold rrG RNotes.PartI.Chapter03.G
    apply tsum_congr
    intro j
    rw [pow_two, hfinite]
  have hH (z : ℂ) : rrH z = RNotes.PartI.Chapter03.H z := by
    unfold rrH RNotes.PartI.Chapter03.H
    apply tsum_congr
    intro j
    rw [show j ^ 2 + j = j * (j + 1) by ring, hfinite]
  have hF (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
      ch02FReal z = RNotes.PartI.Chapter02.T2Analytic.E z := by
    have h := RNotes.PartI.Chapter02.T2Analytic.E_cast z hz0 hz1
    exact (congrArg Complex.re h).symm
  have hR : ch02RReal x = RNotes.PartI.Chapter02.R x := by
    unfold ch02RReal ch02R
    rw [hG, hH, mul_div_assoc, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact (RNotes.PartI.Chapter02.R_eq_of_tendsto
      (RNotes.PartI.Chapter03.RRConvergentBridge.rrApprox_tendsto_real_H_div_G x hx0 hx1)).symm
  have h25pos : 0 < r ^ 25 := pow_pos hr0 _
  have h25lt : r ^ 25 < 1 := pow_lt_one₀ hr0.le hr1 (by decide)
  have hE := RNotes.PartI.Chapter02.T2Analytic.E_pos (r ^ 25) h25pos h25lt
  have hA : ch02A (n : ℝ) = RNotes.PartI.Chapter02.T2Analytic.P r := by
    unfold ch02A RNotes.PartI.Chapter02.T2Analytic.P
    have harg : Real.exp (-2 * Real.pi * Real.sqrt (n : ℝ) / 5) = r := rfl
    have hinv : Real.exp (2 * Real.pi * Real.sqrt (n : ℝ) / 5) = r⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      dsimp [r, t]
      ring
    have hd : Real.exp (-10 * Real.pi * Real.sqrt (n : ℝ)) = r ^ 25 := by
      rw [hr25]
      congr 1
      ring
    rw [harg, hinv, hd, hF r hr0 hr1, hF _ h25pos h25lt]
    ring
  have hfirst := RNotes.PartI.Chapter02.T2Analytic.first_power r hr0 hr1
  rw [hr5, ← hA, ← hR] at hfirst
  have hpos : 0 < ch02RReal x := by
    rw [hR]
    exact RNotes.PartI.Chapter02.T2Analytic.R_pos x hx0 hx1
  have hrad := RNotes.PartI.Chapter03.RRRealQuinticConsequences.radical_inverse
    (t := (ch02A (n : ℝ) + 1) / 2) hpos (by linarith only [hfirst])
  have hnorm : ‖(x : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0] using hx1
  have hgn : rrG (x : ℂ) ≠ 0 := by
    rw [hG]
    exact RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk _ hnorm
  dsimp only
  change rrG (x : ℂ) ≠ 0 ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨hgn, ?_, hnR.le, ?_, ?_⟩
  · rw [← hr25, hF _ h25pos h25lt]
    exact hE.ne'
  · simp only [pow_one]
    nlinarith [sq_nonneg ((ch02A (n : ℝ) + 1) / 2)]
  · change ch02RReal x ^ 1 = _
    simpa only [pow_one, pow_two] using hrad.symm
