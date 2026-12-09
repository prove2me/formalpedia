-- Prove2me | solution 1 for Noba2021.Bridges.classicalCoreDiscountedExitPayoffs
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:40:30.281717+00:00
-- url     : https://prove2.me/submissions/d25ad0bb-3e96-4658-acc6-7a95e3bb23c2

import Theorems.hex_c6.hex_28.Thm_Noba2021_Bridges_classicalCoreExitClockComparison
import Theorems.hex_5b.hex_bd.Thm_Noba2021_Bridges_coordinateExitMeasurableTest
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P F)
    (q a x : ℝ) (hq : 0<q) (hx : x∈Ioo 0 a) :
    let U := firstAbove (fun t w => x+L.X t w) a
    let D := firstBelow (fun t w => x+L.X t w) 0
    (∫ ω, if U ω<D ω then disc q (U ω) else 0 ∂P) =
        (twoSidedExitExpectationCorrected L q a x).toReal ∧
    (∫ ω, if D ω<U ω then disc q (D ω) else 0 ∂P) =
        (Noba2018.Periodic.downExitValue L q a x).toReal := by
  let U := firstAbove (fun t w => x+L.X t w) a
  let D := firstBelow (fun t w => x+L.X t w) 0
  let u (ω : Ω) : ℝ := if U ω<D ω then disc q (U ω) else 0
  let d (ω : Ω) : ℝ := if D ω<U ω then disc q (D ω) else 0
  obtain ⟨G,H,hG,hH,hGH⟩ := Noba2021.Bridges.coordinateExitMeasurableTest q a hq
  let Y (ω : Ω) (t : ℝ≥0) := x+L.X t ω
  have hY : Measurable Y := measurable_pi_lambda _ (fun t =>
    measurable_const.add ((L.adapted t).mono (F.le t) le_rfl))
  have hE (ω : Ω) : G (Y ω)=u ω ∧ H (Y ω)=d ω :=
    hGH (Y ω) (fun t => continuousWithinAt_const.add (L.rightCont ω t))
  have hUm : Measurable u := (funext fun ω => (hE ω).1) ▸ hG.comp hY
  have hDm : Measurable d := (funext fun ω => (hE ω).2) ▸ hH.comp hY
  have hB := (Noba2021.Bridges.discountedTwoExitOrder q hq.le).2.1
  have hU₀ (ω : Ω) : 0≤u ω ∧ u ω≤1 := by
    unfold u
    split_ifs
    · exact hB _
    · norm_num
  have hD₀ (ω : Ω) : 0≤d ω ∧ d ω≤1 := by
    unfold d
    split_ifs
    · exact hB _
    · norm_num
  have hUI : Integrable u P := Integrable.of_bound hUm.aestronglyMeasurable 1
    (Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hU₀ ω).1]; exact (hU₀ ω).2))
  have hDI : Integrable d P := Integrable.of_bound hDm.aestronglyMeasurable 1
    (Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hD₀ ω).1]; exact (hD₀ ω).2))
  have hClock (ω : Ω) := Noba2021.Bridges.classicalCoreExitClockComparison L a x hx ω (L.X_zero ω)
  have he (t : WithTop ℝ≥0) (ht : t≠⊤) :
      Real.exp (-(q*ENNReal.toReal (t:ℝ≥0∞)))=disc q t := by
    rw [disc,if_neg ht,neg_mul]
    rfl
  constructor
  · have hh : twoSidedExitExpectationCorrected L q a x=ENNReal.ofReal (∫ ω,u ω ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hUI (Eventually.of_forall (fun ω => (hU₀ ω).1))]
      unfold twoSidedExitExpectationCorrected
      apply lintegral_congr
      intro ω
      have hEq : twoSidedExitUpTimeCorrected L (a-x) ω = (U ω:ℝ≥0∞) := (hClock ω).1
      have hEq' : twoSidedExitDownTimeCorrected L (-x) ω = (D ω:ℝ≥0∞) := (hClock ω).2
      rw [hEq,hEq']
      change (if (U ω:ℝ≥0∞)<(D ω:ℝ≥0∞)
        then ENNReal.ofReal (Real.exp (-(q*ENNReal.toReal (U ω:ℝ≥0∞)))) else 0) =
        ENNReal.ofReal (if U ω<D ω then disc q (U ω) else 0)
      by_cases h : U ω<D ω
      · have H : (U ω:ℝ≥0∞)<(D ω:ℝ≥0∞) := h
        have ht : (U ω:ℝ≥0∞)≠⊤ := ne_top_of_lt (H.trans_le le_top)
        calc
          _ = ENNReal.ofReal (Real.exp (-(q*ENNReal.toReal (U ω:ℝ≥0∞)))) := if_pos H
          _ = ENNReal.ofReal (disc q (U ω)) := congrArg ENNReal.ofReal (he _ ht)
          _ = _ := congrArg ENNReal.ofReal (if_pos h).symm
      · have H : ¬ (U ω:ℝ≥0∞)<(D ω:ℝ≥0∞) := h
        exact (if_neg H).trans (ENNReal.ofReal_zero.symm.trans (congrArg ENNReal.ofReal (if_neg h).symm))
    rw [hh,ENNReal.toReal_ofReal (integral_nonneg (fun ω => (hU₀ ω).1))]
  · have hh : Noba2018.Periodic.downExitValue L q a x=ENNReal.ofReal (∫ ω,d ω ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hDI (Eventually.of_forall (fun ω => (hD₀ ω).1))]
      unfold Noba2018.Periodic.downExitValue
      apply lintegral_congr
      intro ω
      have hEq : twoSidedExitUpTimeCorrected L (a-x) ω = (U ω:ℝ≥0∞) := (hClock ω).1
      have hEq' : twoSidedExitDownTimeCorrected L (-x) ω = (D ω:ℝ≥0∞) := (hClock ω).2
      rw [hEq,hEq']
      change (if (D ω:ℝ≥0∞)<(U ω:ℝ≥0∞)
        then ENNReal.ofReal (Real.exp (-q*ENNReal.toReal (D ω:ℝ≥0∞))) else 0) =
        ENNReal.ofReal (if D ω<U ω then disc q (D ω) else 0)
      by_cases h : D ω<U ω
      · have H : (D ω:ℝ≥0∞)<(U ω:ℝ≥0∞) := h
        have ht : (D ω:ℝ≥0∞)≠⊤ := ne_top_of_lt (H.trans_le le_top)
        calc
          _ = ENNReal.ofReal (Real.exp (-q*ENNReal.toReal (D ω:ℝ≥0∞))) := if_pos H
          _ = ENNReal.ofReal (disc q (D ω)) := congrArg ENNReal.ofReal (by simpa only [neg_mul] using he _ ht)
          _ = _ := congrArg ENNReal.ofReal (if_pos h).symm
      · have H : ¬ (D ω:ℝ≥0∞)<(U ω:ℝ≥0∞) := h
        exact (if_neg H).trans (ENNReal.ofReal_zero.symm.trans (congrArg ENNReal.ofReal (if_neg h).symm))
    rw [hh,ENNReal.toReal_ofReal (integral_nonneg (fun ω => (hD₀ ω).1))]
