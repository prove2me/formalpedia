-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.finiteActivityOriginAllDiscounts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:19:27.96891+00:00
-- url     : https://prove2.me/submissions/9054d604-7d16-4e40-899d-8cb64bb03767

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_96.hex_eb.Thm_Noba2018_Periodic_Bridges_boundedActualOrigin
import Theorems.hex_83.hex_c4.Thm_Renaud2019_Parisian_Bridges_finiteActivityVolterraAllDiscounts
import Theorems.hex_ee.hex_74.Thm_Noba2018_Periodic_Bridges_rightPrimitiveAverageLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Interval Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hLarge : ∃ t : ℝ, 0 ≤ t ∧ ∀ s ≥ t, q < L.ψ s) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hBV : L.BoundedVariation) (hFinite : L.ν (Iio (0 : ℝ)) < ⊤) :
    rightSlopeZero W = (((q+(L.ν (Iio (0 : ℝ))).toReal)/L.drift^2 : ℝ) : EReal) := by
  let d := L.drift
  let a := q+(L.ν (Iio (0 : ℝ))).toReal
  let μ := L.ν.restrict (Iio (0 : ℝ))
  let J := fun z : ℝ => ∫ y, W (z+y) ∂μ
  letI : IsFiniteMeasure μ := ⟨by
    rw [show μ = L.ν.restrict (Iio (0 : ℝ)) from rfl, Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact hFinite⟩
  have hd : 0 < d := lt_of_not_ge (fun h => hL.1 ⟨hBV,Or.inl h⟩)
  have hMon : Monotone W := by
    intro x y hxy
    by_cases hx : 0 ≤ x
    · exact hW.2.2.2.1 hx (hx.trans hxy) hxy
    · rw [hW.1 x (lt_of_not_ge hx)]
      by_cases hy : 0 ≤ y
      · exact hW.2.1 _ hy
      · rw [hW.1 y (lt_of_not_ge hy)]
  have hNon (x : ℝ) : 0 ≤ W x := by
    by_cases hx : 0 ≤ x
    · exact hW.2.1 x hx
    · rw [hW.1 x (lt_of_not_ge hx)]
  have hJ : Tendsto J (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have H : Tendsto J (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) := by
      apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => W 1)
      · exact Eventually.of_forall fun z =>
          (hMon.measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable
      · have ht : Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
        filter_upwards [ht] with z hz
        filter_upwards [ae_restrict_mem (μ:=L.ν) (measurableSet_Iio (a:=(0 : ℝ)))] with y hy
        rw [Real.norm_eq_abs,abs_of_nonneg (hNon _)]
        exact hMon (by linarith [show y < 0 from hy,show z < 1 from hz])
      · exact integrable_const _
      · filter_upwards [ae_restrict_mem (μ:=L.ν) (measurableSet_Iio (a:=(0 : ℝ)))] with y hy
        have he : (fun z : ℝ => W (z+y)) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => (0 : ℝ)) := by
          have hz : Iio (-y) ∈ 𝓝[>] (0 : ℝ) :=
            mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (neg_pos.mpr hy))
          filter_upwards [hz] with z hz
          exact hW.1 _ (by linarith [show z < -y from hz])
        exact tendsto_const_nhds.congr' he.symm
    simpa using H
  obtain ⟨hJI,hV⟩ := Renaud2019.Parisian.Bridges.finiteActivityVolterraAllDiscounts L hL q hLarge W hW hBV hFinite
  have hWI (z : ℝ) (hz : 0 < z) : IntervalIntegrable W volume 0 z :=
    (hW.2.2.1.mono fun t ht => (show t ∈ Icc (0:ℝ) z from ht).1).intervalIntegrable_of_Icc hz.le
  have hWlim : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 (W 0)) :=
    (hW.2.2.1 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hW0 : W 0 = 1/d := Noba2018.Periodic.Bridges.boundedActualOrigin L hL q W hW hBV
  have hDW : d * W 0 = 1 := by rw [hW0]; field_simp [hd.ne']
  have wAvg := Noba2018.Periodic.Bridges.rightPrimitiveAverageLimit W (W 0) hWI hWlim
  have jAvg := Noba2018.Periodic.Bridges.rightPrimitiveAverageLimit J 0 hJI hJ
  have H := ((wAvg.const_mul a).sub jAvg).div_const d
  have H' : Tendsto (fun x : ℝ => (W x-W 0)/x) (𝓝[>] (0 : ℝ)) (𝓝 (a/d^2)) := by
    have he : a*W 0-0 = a/d := by rw [hW0]; ring
    rw [he,div_div,← pow_two] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin (a:=(0 : ℝ)) (s:=Ioi 0)] with x hx
    have hv := hV x (show 0 < x from hx)
    have hx' : x ≠ 0 := (show 0 < x from hx).ne'
    have heq : d*(W x-W 0) = a*(∫ z in (0 : ℝ)..x, W z)-(∫ z in (0 : ℝ)..x, J z) := by
      change d*W x = 1+a*(∫ z in (0 : ℝ)..x, W z)-(∫ z in (0 : ℝ)..x, J z) at hv
      rw [mul_sub,hDW,hv]; ring
    calc
      _ = (a*(∫ z in (0 : ℝ)..x, W z)-(∫ z in (0 : ℝ)..x, J z))/(x*d) := by
        field_simp [hd.ne',hx'] <;> ring
      _ = _ := by rw [← heq]; field_simp [hd.ne',hx']
  simpa only [rightSlopeZero,Function.comp_def,d,a] using (continuous_coe_real_ereal.continuousAt.tendsto.comp H').liminf_eq
