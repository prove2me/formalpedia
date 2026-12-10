-- Prove2me | solution 1 for Mata2024.Bridges.positiveLegReflectionPath
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:36:18.041476+00:00
-- url     : https://prove2.me/submissions/2cc76b32-27ea-485b-aa27-e935a2c8ce5a

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_0f.hex_e8.Thm_Noba2021_Bridges_positiveWidthReflectionPath
import Theorems.hex_43.hex_34.Thm_Noba2021_Bridges_negativeTimeRegulatorZero
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Theorems.hex_36.hex_ff.Thm_Noba2021_Bridges_distinctContactWithoutMeasurablePath
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (hy : IsCadlag Y) (b x : ℝ) (hb : 0 < b) :
    let y (t : ℝ) := if t < 0 then 0 else x+Y t.toNNReal
    let L (t : ℝ≥0) := Lst y b (t : ℝ)
    let R (t : ℝ≥0) := Rst y b (t : ℝ)
    Monotone L ∧ Monotone R ∧ 0 ≤ L 0 ∧ 0 ≤ R 0 ∧
    (∀ t, ContinuousWithinAt L (Ici t) t) ∧ (∀ t, ContinuousWithinAt R (Ici t) t) ∧
    (∀ t, x+Y t-L t+R t ∈ Icc 0 b) ∧
    pathMeasure L {t : ℝ | 0 ≤ t ∧ x+Y t.toNNReal-L t.toNNReal+R t.toNNReal = b}ᶜ = 0 ∧
    pathMeasure R {t : ℝ | 0 ≤ t ∧ x+Y t.toNNReal-L t.toNNReal+R t.toNNReal = 0}ᶜ = 0 ∧
    pathMeasure L ⟂ₘ pathMeasure R := by
  dsimp only
  let y (t : ℝ) := if t < 0 then 0 else x+Y t.toNNReal
  let L (t : ℝ≥0) := Lst y b (t : ℝ)
  let R (t : ℝ≥0) := Rst y b (t : ℝ)
  have hy' := Noba2021.Bridges.initialAtomPathHyp Y hy x b hb
  obtain ⟨hB,U,V,hU,hV,hUs,hVs⟩ :=
    Noba2021.Bridges.positiveWidthReflectionPath y b hy'
  have hu0 (s : ℝ) (hs : s < 0) : U s = 0 := by
    simpa only [hU] using (Noba2021.Bridges.negativeTimeRegulatorZero y b hy'.neg s hs).1
  have hv0 (s : ℝ) (hs : s < 0) : V s = 0 := by
    simpa only [hV] using (Noba2021.Bridges.negativeTimeRegulatorZero y b hy'.neg s hs).2
  have hU₀ := Noba2021.Bridges.atomStieltjesBridge U hu0
  have hV₀ := Noba2021.Bridges.atomStieltjesBridge V hv0
  have hreg (A : StieltjesFunction ℝ) : ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s : ℝ≥0 => A (s : ℝ)) (Ici t) t := fun t =>
    (A.right_continuous (t : ℝ)).comp NNReal.continuous_coe.continuousWithinAt
      (fun _ hs => by exact_mod_cast hs)
  have hEl : (fun t : ℝ≥0 => U (t : ℝ)) = L := by simp [L,hU]
  have hEr : (fun t : ℝ≥0 => V (t : ℝ)) = R := by simp [R,hV]
  have hBB (s : ℝ) : y s-U s+V s ∈ Icc 0 b := by simpa [hU,hV] using hB s
  have hSupp := Noba2021.Bridges.distinctContactWithoutMeasurablePath
    U.measure V.measure (fun s => y s-U s+V s) b hb hBB hU₀.2 hV₀.2
    (by simpa only [hU,hV] using hUs) (by simpa only [hU,hV] using hVs)
  change Monotone L ∧ Monotone R ∧ 0 ≤ L 0 ∧ 0 ≤ R 0 ∧
    (∀ t, ContinuousWithinAt L (Ici t) t) ∧ (∀ t, ContinuousWithinAt R (Ici t) t) ∧
    (∀ t, x+Y t-L t+R t ∈ Icc 0 b) ∧
    pathMeasure L {t : ℝ | 0 ≤ t ∧ x+Y t.toNNReal-L t.toNNReal+R t.toNNReal = b}ᶜ = 0 ∧
    pathMeasure R {t : ℝ | 0 ≤ t ∧ x+Y t.toNNReal-L t.toNNReal+R t.toNNReal = 0}ᶜ = 0 ∧
    pathMeasure L ⟂ₘ pathMeasure R
  rw [← hEl,← hEr,hU₀.1,hV₀.1]
  refine ⟨U.mono.comp NNReal.coe_mono,V.mono.comp NNReal.coe_mono,?_,?_,hreg U,hreg V,?_,?_,?_,hSupp.2.2⟩
  · simpa only [NNReal.coe_zero,hu0 (-1) (by norm_num)] using U.mono (show (-1:ℝ) ≤ 0 by norm_num)
  · simpa only [NNReal.coe_zero,hv0 (-1) (by norm_num)] using V.mono (show (-1:ℝ) ≤ 0 by norm_num)
  · intro t
    simpa only [y,not_lt.mpr t.coe_nonneg,if_false,Real.toNNReal_coe] using hBB (t:ℝ)
  · have H : {t : ℝ | 0 ≤ t ∧ x+Y t.toNNReal-U (t.toNNReal:ℝ)+V (t.toNNReal:ℝ) = b} =
        {t : ℝ | 0 ≤ t ∧ y t-U t+V t = b} := by
      ext t
      constructor <;> rintro ⟨ht,h⟩ <;> refine ⟨ht,?_⟩ <;>
        simpa [y,not_lt.mpr ht,Real.coe_toNNReal _ ht] using h
    rw [H]
    exact hSupp.1
  · have H : {t : ℝ | 0 ≤ t ∧ x+Y t.toNNReal-U (t.toNNReal:ℝ)+V (t.toNNReal:ℝ) = 0} =
        {t : ℝ | 0 ≤ t ∧ y t-U t+V t = 0} := by
      ext t
      constructor <;> rintro ⟨ht,h⟩ <;> refine ⟨ht,?_⟩ <;>
        simpa [y,not_lt.mpr ht,Real.coe_toNNReal _ ht] using h
    rw [H]
    exact hSupp.2.1
