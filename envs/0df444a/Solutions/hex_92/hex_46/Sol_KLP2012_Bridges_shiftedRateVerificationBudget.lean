-- Prove2me | solution 1 for KLP2012.Bridges.shiftedRateVerificationBudget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:32:17.827763+00:00
-- url     : https://prove2.me/submissions/598c43fb-17d3-4fbc-a6e3-608a987bd8ed

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_d5.hex_ad.Thm_KLP2012_Bridges_smoothShiftedRateBudget
import Theorems.hex_44.hex_3c.Thm_KLP2012_Bridges_smoothRateHJBRightAverage
import Theorems.hex_f3.hex_41.Thm_KLP2012_Bridges_strategyValueRateBound
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (ell : ℝ → ℝ≥0 → Ω → ℝ) (hEll : AdmissibleRateFamily X δ ell)
    (v : ℝ → ℝ) (hvalue : ∀ x ≥ (0 : ℝ), strategyValue X q x δ (ell x) = v x)
    (hsmooth : SufficientlySmooth X v)
    (hzero : ContinuousWithinAt v (Ici 0) 0)
    (hHJB : generatorHJB X q δ (fun z : ℝ => if z < 0 then 0 else v z)) :
    ∀ x ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ l : ℝ≥0 → Ω → ℝ,
      AdmissibleRate X x δ l → strategyValue X q x δ l ≤ v (x+ε) := by 
  intro x hx ε hε l hL
  let F (z : ℝ) := if z<0 then 0 else v z
  have hδ0 := hδ.1.le
  have hEq (z : ℝ) (hz : 0≤z) : F z=v z := if_neg (not_lt.mpr hz)
  have hM (z : ℝ) : 0≤F z ∧ F z≤δ/q := by
    by_cases h : z<0
    · simp only [F,if_pos h,le_refl,true_and]
      exact div_nonneg hδ0 hq.le
    · have hz := le_of_not_gt h
      rw [hEq z hz,←hvalue z hz]
      exact KLP2012.Bridges.strategyValueRateBound X q z δ hq (ell z) (hEll z hz)
  have hf0 (z : ℝ) (hz : z<0) : F z=0 := if_pos hz
  have hs : SufficientlySmooth X F := by
    exact ⟨fun h=>(hsmooth.1 h).congr (fun z hz=>hEq z (mem_Ioi.mp hz).le),
      fun h=>(hsmooth.2 h).congr (fun z hz=>hEq z (mem_Ioi.mp hz).le)⟩
  have hC : ContinuousOn F (Ici 0) := by
    have hvc : ContinuousOn v (Ioi 0) := by
      by_cases hb : X.BoundedVariation
      · exact (hsmooth.1 hb).continuousOn
      · exact (hsmooth.2 hb).continuousOn
    have hv : ContinuousOn v (Ici 0) := by
      intro y hy
      rcases (mem_Ici.mp hy).eq_or_lt with h | h
      · simpa only [←h] using hzero
      · exact (hvc.continuousAt (Ioi_mem_nhds h)).continuousWithinAt
    exact hv.congr hEq
  have hxe : 0<x+ε := add_pos_of_nonneg_of_pos hx hε
  have hc := hC.continuousAt (Ici_mem_nhds hxe)
  have hHF : generatorHJB X q δ F := hHJB
  apply le_of_forall_pos_le_add
  intro ζ hζ
  have hh : {z : ℝ | F z ≤ F (x+ε)+ζ} ∈ 𝓝 (x+ε) := by
    refine hc (Iic_mem_nhds (lt_add_of_pos_right _ hζ))
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hh
  let η := r/4
  have hη : 0<η := by dsimp [η]; linarith
  obtain ⟨μ,g,hm,hsupp,hAvg,hG,hgm,hgz,hGH⟩ :=
    KLP2012.Bridges.smoothRateHJBRightAverage X F q δ η (δ/q) hη hM hf0 hC hs hHF
  letI : IsProbabilityMeasure μ := hm
  have hgJ : ∀ y≥0,∀ r∈Icc (0:ℝ) δ,X.generator g y-q*g y-r*deriv g y+r≤0 := hGH
  have hD := KLP2012.Bridges.smoothShiftedRateBudget X q δ x ε hq hδ0 hx hε l hL g hG
    (3*η) (δ/q) (mul_pos (by norm_num) hη) hgz hgm hgJ
  have hTop : g (x+ε)≤F (x+ε)+ζ := by
    rw [hAvg]
    have hFm : Measurable F := by
      have hV : Continuous (fun z=>v (max z 0)) :=
        (hC.congr (fun z hz=> (hEq z hz).symm)).comp_continuous
          (continuous_id.max continuous_const) (fun z=>mem_Ici.mpr (le_max_right _ _))
      have e : F = fun z=>if z<0 then 0 else v (max z 0) := by
        funext z
        by_cases hz : z<0
        · simp [F,hz]
        · simp [F,hz,max_eq_left (not_lt.mp hz)]
      rw [e]
      exact measurable_const.ite measurableSet_Iio hV.measurable
    have hI : Integrable (fun z=>F (x+ε+z)) μ := by
      apply (integrable_const (δ/q)).mono' ((hFm.comp (measurable_const.add measurable_id)).aestronglyMeasurable)
      exact ae_of_all _ (fun z=>by
        change ‖F (x+ε+z)‖≤δ/q
        rw [Real.norm_eq_abs,abs_of_nonneg (hM _).1]
        exact (hM _).2)
    have he : ∀ᵐ z ∂μ, F (x+ε+z)≤F (x+ε)+ζ := by
      filter_upwards [hsupp] with z hz
      have hab : x+ε+z∈Metric.ball (x+ε) r := by
        rw [Metric.mem_ball,Real.dist_eq,show x+ε+z-(x+ε)=z by ring,abs_of_nonneg (hη.le.trans hz.1)]
        linarith [hz.2,show η=r/4 from rfl]
      exact hBall hab
    simpa only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using
      integral_mono_ae hI (integrable_const (F (x+ε)+ζ)) he
  rw [hEq (x+ε) hxe.le] at hTop
  exact hD.trans hTop
