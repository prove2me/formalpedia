-- Prove2me | solution 1 for Kyprianou.Ch05.levyCountableHitRegularOfMeanTendstoOneV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:39:30.371876+00:00
-- url     : https://prove2.me/submissions/ad831344-4843-42e2-b231-405d2f71d5ea

import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_f8.hex_df.Thm_Kyprianou_Ch05_levyDiscountedHitPathRepresentationV1
import Theorems.hex_e9.hex_1e.Thm_Kyprianou_Ch02_aemeasurableWholePathOfIsLevyProcessV1
import Theorems.hex_1a.hex_b3.Thm_Kyprianou_Ch05_levyCountableHitClockV1
import Theorems.hex_32.hex_a5.Thm_Kyprianou_Ch05_countableDiscountedClockEqOneV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A countable family whose singleton discounted hitting means tend to one
is regular at zero. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (H : ℝ → ℝ≥0∞)
    (hH : ∀ z, H z = ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = z then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P)
    (y : ℕ → ℝ) (hlim : Tendsto (fun n => (H (y n)).toReal) atTop (nhds 1)) :
    P {w | (⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y j} w) = 0} = 1 := by
  let A (n : ℕ) (w : Ω) := ⨆ t : Ioi (0 : ℝ≥0), if X t w = y n then
    ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0
  let Z (w : Ω) := ⨆ n : ℕ, A n w
  obtain ⟨g,hg,he⟩ := Kyprianou.Ch05.levyDiscountedHitPathRepresentationV1 P X hX F hF
  have hpath := Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 P X hX
  have hAm (n : ℕ) : AEMeasurable (A n) P :=
    ((hg.comp (measurable_prodMk_left (x := y n))).comp_aemeasurable hpath).congr (he (y n))
  have hZm : AEMeasurable Z P := AEMeasurable.iSup hAm
  have hAb (n : ℕ) (w : Ω) : A n w ≤ 1 := by
    apply iSup_le
    intro t
    split_ifs
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.1.2))
    · exact zero_le
  have hZb (w : Ω) : Z w ≤ 1 := iSup_le (fun n => hAb n w)
  have hHb (n : ℕ) : H (y n) ≤ 1 := by
    rw [hH]
    exact (lintegral_mono (fun w => hAb n w)).trans_eq (by simp)
  have hco (n : ℕ) : ENNReal.ofReal (H (y n)).toReal = H (y n) :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hHb n))
  have hl : Tendsto (fun n => H (y n)) atTop (nhds 1) := by
    simpa only [Function.comp_def, hco, ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim)
  have hm (n : ℕ) : H (y n) ≤ ∫⁻ w, Z w ∂P := by
    rw [hH]
    exact lintegral_mono (fun w => le_iSup (fun j => A j w) n)
  have hlow : 1 ≤ ∫⁻ w, Z w ∂P := le_of_tendsto' hl hm
  have hae : ∀ᵐ w ∂P, Z w = 1 :=
    ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall hZb)
      (ne_top_of_le_ne_top ENNReal.one_ne_top
        ((lintegral_mono hZb).trans_eq (by simp))) aemeasurable_const (by simpa using hlow)
  have hzero : ∀ᵐ w ∂P, (⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y j} w) = 0 := by
    filter_upwards [hae] with w hw
    have h := (Kyprianou.Ch05.countableDiscountedClockEqOneV1 (fun t => X t w) y).mp hw
    simpa only [Kyprianou.Ch03.firstHittingTime, mem_singleton_iff] using h
  have hs := Kyprianou.Ch05.levyCountableHitClockV1 P F X hX hF y
  have hB : MeasurableSet {w | (⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y j} w) = 0} := by
    have h := F.le 0 _ (hs 0)
    convert h using 1
    ext w
    exact ⟨fun hw => le_of_eq hw, fun hw => le_antisymm hw bot_le⟩
  simpa using (ae_iff_measure_eq hB.nullMeasurableSet).1 hzero
