-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_15_9_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:08:18.964685+00:00
-- url     : https://prove2.me/submissions/86453304-5485-470f-b5c5-2049be96e064

import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_09.hex_63.Def_RamanujanLostNotebook_PartI_ch15_ch15V35
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_e5.hex_5b.Def_RNotes_PartI_Chapter15_Entry_15_9_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_15_9_1`

Title: Order-thirty-five algebraic integral.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.9.1, p. 364, unnumbered.
Follows from: `RNotes.PartI.Chapter15.Entry_15_9_1.entry_15_9_1`. Proves the statement def `RNotes.PartI.Chapter15.entry_15_9_1`: ∫_0^q t f(t)f(t^5)f(t^7)f(t^35) dt = ∫_0^{v35 q} t/sqrt((1+t-t^2)(1-5t-9t^3-5t^5-t^6)) dt on the increasing branch, via `Entry1591Real.entry_of_squared_derivative` and `Entry1591Analytic.squared_derivative`. Same integrands and limits as the node. Confidence high.
Difference: The node adds two `IntervalIntegrable` conjuncts (the F-product integrand on 0..q, and t/sqrt(...) on 0..ch15V35 q); rnote states only the equation, so both must be reproved (the second needs positivity of the radicand on [0, v35 q], which holds for q < exp(-2π/√35)).
Difference: Domain: rnote hypothesis is `domain q ∧ q ≤ exp(-2π/√35)`; the node has the strict `q < exp(-2π/√35)`, so rnote covers the node.
Difference: rnote `f` and `v35 q = q * f q * f (q^35) / (f (q^5) * f (q^7))` versus platform `ch15F`, `ch15V35`. The platform definitions `ch15Elliptic`, `ch15Epsilon`, `ch15G`, `ch15V*`, `ch15W15` are not vendored under p2m/Definitions, so their formulas were compared only through the node's natural-language text.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI

open Set
open RNotes.PartI.Chapter15 (f v35)
open RNotes.PartI.Chapter15.Entry1591Real
  (J P qStar qStar_lt_one v_pos v_zero v_continuousAt deriv_pos_on_branch)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Set
open RNotes.PartI.Chapter15 (f v35)
open RNotes.PartI.Chapter15.Entry1591Real
  (J P qStar qStar_lt_one v_pos v_zero v_continuousAt deriv_pos_on_branch)
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < Real.exp (-2 * Real.pi / Real.sqrt 35)) :
    IntervalIntegrable (fun t : ℝ => t * ch15F t * ch15F (t ^ 5) * ch15F (t ^ 7) * ch15F (t ^ 35)) volume 0 q ∧
    IntervalIntegrable (fun t : ℝ => t / Real.sqrt ((1 + t - t ^ 2) * (1 - 5 * t - 9 * t ^ 3 - 5 * t ^ 5 - t ^ 6))) volume 0 (ch15V35 q) ∧
    (∫ t in 0..q, t * ch15F t * ch15F (t ^ 5) * ch15F (t ^ 7) * ch15F (t ^ 35)) = (∫ t in 0..(ch15V35 q), t / Real.sqrt ((1 + t - t ^ 2) * (1 - 5 * t - 9 * t ^ 3 - 5 * t ^ 5 - t ^ 6))) := by
  change q < qStar at hq1
  have hqLt : q < 1 := hq1.trans qStar_lt_one
  change IntervalIntegrable J volume 0 q ∧
    IntervalIntegrable (fun t : ℝ => t / Real.sqrt (P t)) volume 0 (v35 q) ∧
    (∫ t in 0..q, J t) =
      (∫ t in 0..v35 q, t / Real.sqrt (P t))
  have hvq : 0 < v35 q := v_pos hq0 hqLt
  -- The Euler-product integrand is continuous even at the left endpoint.
  have hJ : ContinuousOn J (Icc 0 q) := by
    intro t ht
    have ht1 : t < 1 := ht.2.trans_lt hqLt
    have hf (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
        ContinuousAt f s := by
      have hn : ‖(s : ℂ)‖ < 1 := by
        simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0] using hs1
      exact (RNotes.PartI.Chapter02.ProductDerivative.hasDerivAt_fm hn).real_of_complex.continuousAt
    have hp (n : ℕ) (hn : 0 < n) :
        ContinuousAt (fun y : ℝ => f (y ^ n)) t :=
      ContinuousAt.comp' (f := fun y : ℝ => y ^ n) (x := t)
        (hf (t ^ n) (pow_nonneg ht.1 _) (pow_lt_one₀ ht.1 ht1 hn.ne'))
        (continuousAt_id.pow n)
    have hid : ContinuousAt (fun y : ℝ => y) t := continuousAt_id
    exact ((((hid.mul (hf t ht.1 ht1)).mul (hp 5 (by decide))).mul
      (hp 7 (by decide))).mul (hp 35 (by decide))).continuousWithinAt
  -- The continuous image of the nome interval contains every point
  -- between 0 and v35 q. Strictness of hq1 keeps every nonzero preimage
  -- strictly below the turning point.
  have hvc : ContinuousOn v35 (Icc 0 q) := by
    intro t ht
    have ha : |t| < 1 := by
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans_lt hqLt
    exact (v_continuousAt ha).continuousWithinAt
  have hP : ∀ y ∈ Icc 0 (v35 q), 0 < P y := by
    intro y hy
    have hmem : y ∈ Icc (v35 0) (v35 q) := by
      rw [v_zero]
      exact hy
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hq0.le hvc hmem
    rw [← he]
    by_cases ht0 : t = 0
    · rw [ht0, v_zero]
      norm_num [P]
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (fun h => ht0 (Eq.symm h))
      have htq : t < qStar := ht.2.trans_lt hq1
      have ht1 : t < 1 := ht.2.trans_lt hqLt
      have hsq := RNotes.PartI.Chapter15.Entry1591Analytic.squared_derivative t htpos ht1
      have hv := v_pos htpos ht1
      have hd := deriv_pos_on_branch htpos htq
      have hpositive := pow_pos (mul_pos hv hd) 2
      by_contra! hn
      have hnonpos := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (J t)) hn
      linarith only [hsq, hpositive, hnonpos]
  have hden : Continuous (fun t : ℝ => Real.sqrt (P t)) := by
    unfold P
    fun_prop
  have hg : ContinuousOn (fun t : ℝ => t / Real.sqrt (P t)) (Icc 0 (v35 q)) := by
    intro t ht
    have hne := (Real.sqrt_pos.2 (hP t ht)).ne'
    have hid : ContinuousAt (fun y : ℝ => y) t := continuousAt_id
    exact (hid.div hden.continuousAt hne).continuousWithinAt
  refine ⟨hJ.intervalIntegrable_of_Icc hq0.le,
    hg.intervalIntegrable_of_Icc hvq.le, ?_⟩
  -- The pinned chapter theorem supplies the integral equality itself.
  have h := RNotes.PartI.Chapter15.Entry_15_9_1.entry_15_9_1 q
  unfold RNotes.PartI.Chapter15.entry_15_9_1 at h
  exact h ⟨⟨hq0, hqLt⟩, hq1.le⟩
