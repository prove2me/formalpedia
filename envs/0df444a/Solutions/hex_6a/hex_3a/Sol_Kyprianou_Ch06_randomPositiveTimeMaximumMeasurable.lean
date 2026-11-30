-- Prove2me | solution 1 for Kyprianou.Ch06.randomPositiveTimeMaximumMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:41:04.497877+00:00
-- url     : https://prove2.me/submissions/d336d83a-9237-475f-ab81-2cd7c706e12a

import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_49.hex_bf.Thm_Kyprianou_Ch04_levyJointMeasurableVersionV1
import Theorems.hex_79.hex_21.Thm_Kyprianou_Ch03_supInfCadlagDyadicExtremaLimitsV1
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (hX : IsRealLevyProcess P X) (e : Ω → NNReal)
    (he : Measurable e) (hepos : ∀ᵐ w ∂P, 0 < e w) :
    AEMeasurable (fun w => runningMaximum X (e w) w) P ∧
      ∀ β : ℝ, 0 ≤ β → 0 < ∫ w, Real.exp (-β * runningMaximum X (e w) w) ∂P := by
  let Y : NNReal → Ω → ℝ := fun t w => if t = 0 then 0 else X t w
  have hY := Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX
  obtain ⟨Z,hZ,hZY⟩ := Kyprianou.Ch04.levyJointMeasurableVersionV1 P Y hY
  have hZX : ∀ᵐ w ∂P, ∀ t, Z t w = X t w := by
    filter_upwards [hZY,hX.2.1] with w hw hz
    intro t
    rw [hw t]
    by_cases ht : t = 0
    · simp [Y,ht,hz]
    · simp [Y,ht]
  have hCad := Kyprianou.Ch06.Bridges.genericCadlag P X hX.2.2.2.2
  let g (n : ℕ) (w : Ω) : ℝ :=
    ⨆ i : Fin (2 ^ n + 1), Z ((i.val : NNReal) * (e w / ((2 ^ n : ℕ) : NNReal))) w
  have hg (n : ℕ) : Measurable (g n) := by
    apply Measurable.iSup
    intro i
    exact hZ.comp (show Measurable (fun w : Ω =>
      ((i.val : NNReal) * (e w / ((2 ^ n : ℕ) : NNReal)),w)) from
      (measurable_const.mul (he.div_const _)).prodMk measurable_id)
  have hlim : ∀ᵐ w ∂P, Tendsto (fun n => g n w) atTop
      (𝓝 (runningMaximum X (e w) w)) := by
    filter_upwards [hZX,hCad,hepos] with w hw hcad hp
    have ht := (Kyprianou.Ch03.supInfCadlagDyadicExtremaLimitsV1
      (fun t => X t w) hcad (e w) hp).1
    simpa only [g, hw, iSup, runningMaximum, LevyExtrema.SBA.runSup] using ht
  have hm := aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (hg n).aemeasurable) hlim
  refine ⟨hm, ?_⟩
  intro β hβ
  have hnonneg : ∀ᵐ w ∂P, 0 ≤ runningMaximum X (e w) w := by
    filter_upwards [hCad,hX.2.1] with w hcad hzero
    have hb := Kyprianou.Ch03.reflectionSignedCompactBoundV1
      (fun t => X t w) hcad 1 (e w)
    have hb' : BddAbove ((fun t => X t w) '' Icc 0 (e w)) := by simpa using hb
    rw [runningMaximum, ← hzero]
    exact le_csSup hb' ⟨0, ⟨le_rfl,zero_le⟩,rfl⟩
  let f : Ω → ℝ := fun w => Real.exp (-β * runningMaximum X (e w) w)
  have hfm : AEMeasurable f P := (aemeasurable_const.mul hm).exp
  have hfi : Integrable f P := by
    apply Integrable.of_bound hfm.aestronglyMeasurable 1
    filter_upwards [hnonneg] with w hw
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) hw)
  apply (integral_pos_iff_support_of_nonneg (fun w => (Real.exp_pos _).le) hfi).mpr
  have hs : Function.support f = univ := by
    ext w
    simp [f, Real.exp_ne_zero]
  rw [hs,measure_univ]
  exact zero_lt_one
