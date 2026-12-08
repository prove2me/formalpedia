-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_stopped_cash_bound_running_sup
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:26:44.876992+00:00
-- url     : https://prove2.me/submissions/1a06b37d-318d-4c4b-a487-bbd2a926677b

import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
import Theorems.hex_56.hex_47.Thm_AvramDividend_Classical_dividendMeasure_Ico_zero_eq_dividendValue
import Theorems.hex_4f.hex_22.Thm_AvramDividend_Classical_dividendMeasure_singleton_eq_rightLimit_sub
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
import Definitions.hex_25.hex_03.Def_AvramDividend_Classical_Reflection
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x q : ℝ) (hx : 0 ≤ x) (hq : 0 ≤ q)
    (hD : IsAdmissible X x D) (w : Ω) (s T : ℝ≥0) (hs : s ≤ T)
    (hR : (s:ℝ≥0∞) ≤ ruinTime X x D w) :
    let C := ∫⁻ t in paymentTimes (ruinTime X x D w) ∩ {t | t < (s:ℝ) ∨ t=0},
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D w)
    C ≤ ENNReal.ofReal (x+runningSup X T w) := by
  let μ := dividendMeasure D w
  have Hx := runningSup_monotone_and_path_le X w
  have hS (t : ℝ≥0) (ht : t ≤ T) : X.X t w ≤ runningSup X T w :=
    (Hx.2 t).trans (Hx.1 ht)
  have hS₀ : 0 ≤ runningSup X T w := by simpa [X.X_zero] using hS 0 zero_le
  have hCI : ∀ t≥(0:ℝ), ENNReal.ofReal (Real.exp (-(q*t))) ≤ 1 := by
    intro t ht
    simpa using ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq ht)))
  by_cases h0 : s=0
  · have H : paymentTimes (ruinTime X x D w) ∩ {t | t < (s:ℝ) ∨ t=0} = ({0}:Set ℝ) := by
      ext t
      change ((0≤t ∧ (t=0 ∨ ENNReal.ofReal t < ruinTime X x D w)) ∧ _) ↔ _
      simp [h0]; grind
    rw [H,lintegral_singleton]
    have hD0 := dividendMeasure_singleton_eq_rightLimit_sub D hD.1 w 0
    have H' := hD.2 w 0 (Or.inl rfl)
    rw [hD.1.1 w] at hD0
    simp [riskProcess,hD.1.1 w,X.X_zero] at H'
    have hh : dividendMeasure D w ({0}:Set ℝ) = ENNReal.ofReal (rightLimit D 0 w) := by simpa using hD0
    simp only [mul_zero,neg_zero,Real.exp_zero,ENNReal.ofReal_one,one_mul]
    rw [hh]
    exact ENNReal.ofReal_le_ofReal (H'.trans (le_add_of_nonneg_right hS₀))
  · have hpos : 0 < s := pos_iff_ne_zero.mpr h0
    have H : paymentTimes (ruinTime X x D w) ∩ {t | t < (s:ℝ) ∨ t=0} = Ico 0 (s:ℝ) := by
      ext t
      change ((0≤t ∧ (t=0 ∨ ENNReal.ofReal t < ruinTime X x D w)) ∧ _) ↔ _
      constructor
      · rintro ⟨⟨ht,_⟩,hl|rfl⟩
        · exact ⟨ht,hl⟩
        · exact ⟨le_rfl,by exact_mod_cast hpos⟩
      · rintro ⟨ht,hl⟩
        have hh : ENNReal.ofReal t < (s:ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hpos)).mpr hl
        exact ⟨⟨ht,Or.inr (hh.trans_le hR)⟩,Or.inl hl⟩
    rw [H]
    have hDlim := (hD.1.2.2.1 w s).tendsto.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
    haveI : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hpos⟩
    have hDle : D s w ≤ x+runningSup X T w := by
      apply le_of_tendsto hDlim
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hh := hD.2 w t (Or.inr ((ENNReal.coe_lt_coe.mpr ht).trans_le hR))
      have hDv := hD.1.2.1 w (show (0:ℝ≥0) ≤ t from zero_le)
      have hdL := (show D t w ≤ rightLimit D t w from
        AvramDividend.Classical.dividendStrategy_le_rightLimit D hD.1 w t)
      change rightLimit D t w-D t w ≤ x+X.X t w-D t w at hh
      linarith [hS t (ht.le.trans hs)]
    calc
      _ ≤ μ (Ico 0 (s:ℝ)) := by
        rw [← Measure.restrict_apply_univ,← one_mul ((μ.restrict (Ico 0 (s:ℝ))) univ),← lintegral_const]
        exact setLIntegral_mono' measurableSet_Ico (fun t ht => hCI t ht.1)
      _ = ENNReal.ofReal (D s w) := dividendMeasure_Ico_zero_eq_dividendValue D hD.1 w s
      _ ≤ _ := ENNReal.ofReal_le_ofReal hDle
