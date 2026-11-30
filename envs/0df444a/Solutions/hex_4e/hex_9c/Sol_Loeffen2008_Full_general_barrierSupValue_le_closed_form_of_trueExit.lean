-- Prove2me | solution 1 for Loeffen2008.Full.general_barrierSupValue_le_closed_form_of_trueExit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:46:18.703693+00:00
-- url     : https://prove2.me/submissions/8c9087fa-94b7-4a10-949c-5948dbea91ed

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.ENNReal.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.GCongr
import Theorems.hex_0d.hex_42.Thm_AvramDividend_Classical_killed_firstRecord_grid_geometric_expected_upper_of_step
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Theorems.hex_dd.hex_8a.Thm_AvramDividend_Classical_chat12_ofReal_geometric_tsum_unshifted
import Theorems.hex_1f.hex_42.Thm_AvramDividend_Classical_barrierSup_stopped_indicator_reward_le_killed_record_tsum
import Theorems.hex_68.hex_99.Thm_AvramDividend_Classical_barrierSupValue_le_sum_expected_firstRecord_budgets
import Theorems.hex_cd.hex_7b.Thm_AvramDividend_Classical_killed_firstRecord_discount_reward_measurable
import Theorems.hex_5f.hex_4b.Thm_Loeffen2008_Full_general_killed_firstRecord_next_expected_le_current_mul_twoSided

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

private theorem loeffenGridUpper
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (a ε : ℝ) (ha : 0 < a)
    (hε : 0 < ε) (p : ℝ) (hp : 0 ≤ p)
    (hExit : (∫⁻ ω, if (⨅ (t : ℝ≥0) (_ : ε < X.X t ω), (t : ℝ≥0∞)) <
        (⨅ (t : ℝ≥0) (_ : X.X t ω < -a), (t : ℝ≥0∞)) then
      ENNReal.ofReal (Real.exp (-(q * ENNReal.toReal
        (⨅ (t : ℝ≥0) (_ : ε < X.X t ω), (t : ℝ≥0∞)))))
    else 0 ∂P) = ENNReal.ofReal p) :
    ∀ n : ℕ, (∫⁻ ω, if twoSidedExitUpTime X ((n : ℝ) * ε) ω <
        barrierRuinTime X a ω then
      ENNReal.ofReal (ε * Real.exp
        (-(q * (twoSidedExitUpTime X ((n : ℝ) * ε) ω).toReal)))
    else 0 ∂P) ≤ ENNReal.ofReal (ε * p ^ n) := by
  let w : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    if twoSidedExitUpTime X ((n : ℝ) * ε) ω <
        barrierRuinTime X a ω then
      ENNReal.ofReal (ε * Real.exp
        (-(q * (twoSidedExitUpTime X ((n : ℝ) * ε) ω).toReal)))
    else 0
  have hw : ∀ n ω, w n ω =
      if twoSidedExitUpTime X (0 + (n : ℝ) * ε) ω <
          barrierRuinTime X a ω then
        ENNReal.ofReal (ε * Real.exp
          (-(q * (twoSidedExitUpTime X (0 + (n : ℝ) * ε) ω).toReal)))
      else 0 := by
    intro n ω
    simp only [zero_add, w]
  have hstep : ∀ n : ℕ,
      (∫⁻ ω, w (n + 1) ω ∂P) ≤
        ENNReal.ofReal p * (∫⁻ ω, w n ω ∂P) := by
    intro n
    have hUpper :=
      Loeffen2008.Full.general_killed_firstRecord_next_expected_le_current_mul_twoSided
        X q hq a ε ha hε n
    rw [hExit] at hUpper
    simpa only [w] using hUpper
  have hGeom :=
    killed_firstRecord_grid_geometric_expected_upper_of_step
      X a 0 q ε p (le_of_lt hq) (le_of_lt hε) hp w hw hstep
  intro n
  simpa only [w] using hGeom n


private theorem loeffenScalarUpper
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (a ε : ℝ)
    (ha : 0 < a) (hε : 0 < ε) (p : ℝ) (hp : 0 ≤ p)
    (hExit : (∫⁻ ω, if
          (⨅ (t : ℝ≥0) (_ : ε < X.X t ω), (t : ℝ≥0∞)) <
          (⨅ (t : ℝ≥0) (_ : X.X t ω < -a), (t : ℝ≥0∞)) then
          ENNReal.ofReal (Real.exp
            (-(q * ENNReal.toReal
              (⨅ (t : ℝ≥0) (_ : ε < X.X t ω), (t : ℝ≥0∞)))))
      else 0 ∂P) = ENNReal.ofReal p) :
    (∑' n : ℕ, (∫⁻ ω, if twoSidedExitUpTime X ((n : ℝ) * ε) ω <
          barrierRuinTime X a ω then
        ENNReal.ofReal (ε * Real.exp
          (-(q * (twoSidedExitUpTime X ((n : ℝ) * ε) ω).toReal)))
      else 0 ∂P)) ≤
      (∑' n : ℕ, ENNReal.ofReal (ε * p ^ n)) := by
  apply ENNReal.tsum_le_tsum
  intro n
  exact loeffenGridUpper
    X q hq a ε ha hε p hp hExit n


private theorem loeffenClosedUpper
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (a ε : ℝ)
    (ha : 0 < a) (hε : 0 < ε) (p : ℝ) (hp : 0 ≤ p)
    (hExit : (∫⁻ ω, if
          (⨅ (t : ℝ≥0) (_ : ε < X.X t ω), (t : ℝ≥0∞)) <
          (⨅ (t : ℝ≥0) (_ : X.X t ω < -a), (t : ℝ≥0∞)) then
          ENNReal.ofReal (Real.exp
            (-(q * ENNReal.toReal
              (⨅ (t : ℝ≥0) (_ : ε < X.X t ω), (t : ℝ≥0∞)))))
      else 0 ∂P) = ENNReal.ofReal p) :
    (∑' n : ℕ, (∫⁻ ω, if twoSidedExitUpTime X ((n : ℝ) * ε) ω <
          barrierRuinTime X a ω then
        ENNReal.ofReal (ε * Real.exp
          (-(q * (twoSidedExitUpTime X ((n : ℝ) * ε) ω).toReal)))
      else 0 ∂P)) ≤
      ENNReal.ofReal ε * (1 - ENNReal.ofReal p)⁻¹ := by
  calc
    (∑' n : ℕ, (∫⁻ ω, if twoSidedExitUpTime X ((n : ℝ) * ε) ω <
          barrierRuinTime X a ω then
        ENNReal.ofReal (ε * Real.exp
          (-(q * (twoSidedExitUpTime X ((n : ℝ) * ε) ω).toReal)))
      else 0 ∂P)) ≤
        (∑' n : ℕ, ENNReal.ofReal (ε * p ^ n)) :=
          loeffenScalarUpper
            X q hq a ε ha hε p hp hExit
    _ = ENNReal.ofReal ε * (1 - ENNReal.ofReal p)⁻¹ :=
          chat12_ofReal_geometric_tsum_unshifted ε p hε.le hp


theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (a ε : ℝ)
    (ha : 0 < a) (hε : 0 < ε) (p : ℝ) (hp : 0 ≤ p)
    (hExit : (∫⁻ ω, if
          (⨅ (t : ℝ≥0) (_ : ε < X.X t ω), (t : ℝ≥0∞)) <
          (⨅ (t : ℝ≥0) (_ : X.X t ω < -a), (t : ℝ≥0∞)) then
          ENNReal.ofReal (Real.exp
            (-(q * ENNReal.toReal
              (⨅ (t : ℝ≥0) (_ : ε < X.X t ω), (t : ℝ≥0∞)))))
      else 0 ∂P) = ENNReal.ofReal p) :
    barrierSupValue X a q ≤
      ENNReal.ofReal ε * (1 - ENNReal.ofReal p)⁻¹ := by
  classical
  let w : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    if twoSidedExitUpTime X ((n : ℝ) * ε) ω <
        barrierRuinTime X a ω then
      ENNReal.ofReal (ε * Real.exp
        (-(q * (twoSidedExitUpTime X ((n : ℝ) * ε) ω).toReal)))
    else 0
  have hw : ∀ n : ℕ, AEMeasurable (w n) P := by
    intro n
    exact (killed_firstRecord_discount_reward_measurable
      X a ((n : ℝ) * ε) ε q).aemeasurable
  have hbudget : ∀ᵐ ω ∂P,
      (∫⁻ t, if t ∈ paymentTimes (barrierRuinTime X a ω)
        then ENNReal.ofReal (Real.exp (-(q * t))) else 0
        ∂(dividendMeasure (runningSup X) ω)) ≤
      (∑' n, w n ω) := by
    apply Filter.Eventually.of_forall
    intro ω
    simpa only [w] using
      (barrierSup_stopped_indicator_reward_le_killed_record_tsum
        X a q ε (le_of_lt hq) hε ω)
  have hBudgetExpected :=
    barrierSupValue_le_sum_expected_firstRecord_budgets
      X a q w hw hbudget
  have hSumUpper :=
    loeffenClosedUpper
      X q hq a ε ha hε p hp hExit
  exact le_trans hBudgetExpected (by simpa only [w] using hSumUpper)
