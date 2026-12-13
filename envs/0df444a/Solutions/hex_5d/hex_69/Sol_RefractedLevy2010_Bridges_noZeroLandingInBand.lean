-- Prove2me | solution 1 for RefractedLevy2010.Bridges.noZeroLandingInBand
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:55:13.524417+00:00
-- url     : https://prove2.me/submissions/3df55d69-8f6e-4e4c-800a-36c1b3c332e0

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_72.hex_54.Thm_RefractedLevy2010_Bridges_predictablePrestate
import Theorems.hex_34.hex_72.Thm_RefractedLevy2010_Bridges_killedMarkedCompensation
import Theorems.hex_55.hex_70.Thm_RefractedLevy2010_Bridges_zeroPhysicalJumpWitness

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) [𝓕.IsRightContinuous]
    [SFinite (X.ν.restrict (Iio (0 : ℝ)))]
    (U : ℝ≥0 → Ω → ℝ) (hU : Adapted 𝓕 U) (hR : Regular U)
    (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime 𝓕 τ)
    (q : ℝ) (d : ℝ → ℝ) (hD : HasDensity P U q τ d)
    (hΔm : ∀ ω, Measurable (fun t : ℝ≥0 => X.X t ω-Function.leftLim (fun s => X.X s ω) t))
    (hJ : ∀ᵐ ω ∂P, ∀ t > 0, U t ω-leftValue U t ω =
      X.X t ω-Function.leftLim (fun s => X.X s ω) t) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) ≤ τ ω →
      U t ω-leftValue U t ω ≠ 0 → U t ω ≠ 0 := by
  classical
  let ν := X.ν.restrict (Iio (0 : ℝ))
  letI : SFinite ν := inferInstanceAs (SFinite (X.ν.restrict (Iio (0 : ℝ))))
  let R (y z : ℝ) : ℝ≥0∞ := if y+z=0 then 1 else 0
  have hR' : Measurable (Function.uncurry R) :=
    measurable_const.ite (measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const)
      measurable_const
  have hξ : Set.Countable {y : ℝ | 0 < ν {z | -z = y}} :=
    Measure.countable_meas_level_set_pos (μ := ν) measurable_neg
  have hνz : ∀ᵐ y ∂volume, ν {z | y+z = 0} = 0 := by
    have heq (y : ℝ) : {z : ℝ | y+z = 0} = {z | -z = y} := by ext z; simp; constructor <;> intro h <;> linarith
    have h0 : ∀ᵐ y ∂volume, ¬ 0 < ν {z | -z = y} := by
      apply ae_iff.mpr
      have he : {y : ℝ | ¬¬ 0 < ν {z | -z = y}} = {y : ℝ | 0 < ν {z | -z = y}} := by ext y; simp only [mem_ofPred_eq,not_not]
      rw [he]
      exact hξ.measure_zero volume
    exact h0.mono fun y hy => by rw [heq]; exact nonpos_iff_eq_zero.mp (le_of_not_gt hy)
  have hZero : (∫⁻ y, ENNReal.ofReal (d y) * (∫⁻ z, R y z ∂ν)) = 0 := by
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [hνz] with y hy
    have hI : (∫⁻ z, R y z ∂ν) = ν {z | y+z=0} := by
      have he : R y = ({z | y+z=0} : Set ℝ).indicator (fun _ => 1) := by
        funext z; by_cases hz : y+z=0 <;> simp [R,hz]
      rw [he]
      have hS : MeasurableSet {z : ℝ | y+z=0} :=
        measurableSet_eq_fun (measurable_const.add measurable_id) measurable_const
      exact lintegral_indicator_one hS
    simp [hI,hy]
  have hComp := RefractedLevy2010.Bridges.killedMarkedCompensation X U hU hR τ hτ q d hD R hR'
  rw [show (∫⁻ y, ENNReal.ofReal (d y) * (∫⁻ z in Iio (0 : ℝ), R y z ∂X.ν)) = 0 from hZero] at hComp
  let H (ω : Ω) (p : ℝ≥0 × ℝ) := if (p.1 : ℝ≥0∞) ≤ τ ω then
    ENNReal.ofReal (Real.exp (-q*(p.1 : ℝ))) * R (leftValue U p.1 ω) p.2 else 0
  let mStd := @Prod.instMeasurableSpace ℝ≥0 Ω inferInstance mΩ
  have hLe : 𝓕.predictable ≤ mStd := by
    apply MeasurableSpace.generateFrom_le
    rintro E (⟨A,hA,rfl⟩ | ⟨t,A,hA,rfl⟩)
    · exact (measurableSet_singleton (0 : ℝ≥0)).prod (𝓕.le 0 A hA)
    · exact (measurableSet_Ioi (a := t)).prod (𝓕.le t A hA)
  have hY : Measurable[mStd] (fun p : ℝ≥0 × Ω => leftValue U p.1 p.2) :=
    (RefractedLevy2010.Bridges.predictablePrestate 𝓕 U hU hR).mono hLe le_rfl
  have hTm : Measurable τ := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  have hTt : Measurable (fun p : Ω × (ℝ≥0 × ℝ) => p.2.1) := measurable_fst.comp measurable_snd
  have hYs : Measurable (fun p : Ω × (ℝ≥0 × ℝ) => leftValue U p.2.1 p.1) :=
    hY.comp (hTt.prodMk measurable_fst)
  have hHm : Measurable (Function.uncurry H) := by
    apply Measurable.ite
    · exact measurableSet_le (ENNReal.continuous_coe.measurable.comp hTt) (hTm.comp measurable_fst)
    · exact ((measurable_const.mul (NNReal.continuous_coe.measurable.comp hTt)).exp.ennreal_ofReal).mul
        (hR'.comp (hYs.prodMk (measurable_snd.comp measurable_snd)))
    · exact measurable_const
  have hBad := RefractedLevy2010.Bridges.zeroPhysicalJumpWitness X H hHm hΔm hComp
  filter_upwards [hBad,hJ] with ω hBad hJ
  intro t ht htle hn hzero
  have h0 := hBad t ht (by simpa only [← hJ t ht] using hn)
  have he : leftValue U t ω+(X.X t ω-Function.leftLim (fun s => X.X s ω) t) = 0 := by
    rw [← hJ t ht]
    linarith
  dsimp only [H] at h0
  rw [if_pos htle] at h0
  change ENNReal.ofReal (Real.exp (-q*(t : ℝ))) * R (leftValue U t ω)
    (X.X t ω-Function.leftLim (fun s => X.X s ω) t) = 0 at h0
  simp only [R,if_pos he,mul_one,ENNReal.ofReal_eq_zero] at h0
  exact h0.not_gt (Real.exp_pos _)
