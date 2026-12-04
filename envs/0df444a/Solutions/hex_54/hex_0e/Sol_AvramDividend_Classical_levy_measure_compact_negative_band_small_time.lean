-- Prove2me | solution 1 for AvramDividend.Classical.levy_measure_compact_negative_band_small_time
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:13:24.012811+00:00
-- url     : https://prove2.me/submissions/190a8df4-208f-48b5-b442-52c8fcb452e2

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_86.hex_08.Thm_AvramDividend_Classical_avram_p2_a_zero_rate_separated_borel_nu_finite
import Theorems.hex_c4.hex_04.Thm_AvramDividend_Classical_avram_p2_j_ui_original_compact_negative_test_real_rate
import Theorems.hex_fa.hex_e4.Thm_AvramDividend_Classical_avram_p2_j_ui_original_compact_test_integrable

open AvramDividend.Classical MeasureTheory Set Filter
open scoped NNReal ENNReal

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (a b : ℝ) (hab : a < b) (hb : b < 0)
    (ha0 : X.ν {a} = 0) (hb0 : X.ν {b} = 0) :
    Tendsto
      (fun t : ℝ≥0 =>
        P {ω | X.X t ω ∈ Icc a b} / ENNReal.ofReal (t : ℝ))
      (nhdsWithin (0 : ℝ≥0) (Ioi 0))
      (nhds (X.ν (Icc a b))) := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability

  obtain ⟨c, hbc, hc0⟩ := exists_between hb
  let μ : Measure ℝ := X.ν.restrict (Iio c)
  have hband : Icc a b ⊆ Iio c := fun _ hx => hx.2.trans_lt hbc
  have hinner : Ioo a b ⊆ Iio c := Ioo_subset_Icc_self.trans hband
  haveI : IsFiniteMeasure μ := by
    apply isFiniteMeasure_restrict.mpr
    apply ne_of_lt
    apply avram_p2_a_zero_rate_separated_borel_nu_finite X
      (Iio c) measurableSet_Iio (-c) (neg_pos.mpr hc0)
    intro x hx
    simpa only [neg_neg, mem_Iic] using (le_of_lt hx)

  have hclosed : μ (Icc a b) = X.ν (Icc a b) :=
    Measure.restrict_eq_self X.ν hband
  have hopen : μ (Ioo a b) = X.ν (Icc a b) :=
    (Measure.restrict_eq_self X.ν hinner).trans
      (measure_congr (Ioo_ae_eq_Icc' ha0 hb0))

  let L := nhdsWithin (0 : ℝ≥0) (Ioi 0)
  have hpos : ∀ᶠ t : ℝ≥0 in L, 0 < (t : ℝ) :=
    self_mem_nhdsWithin
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) L
      (nhdsWithin (0 : ℝ) (Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨(NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds,
      hpos⟩

  let rate (f : ℝ → ℝ) (t : ℝ≥0) :=
    ENNReal.ofReal (∫ ω, f (X.X t ω) ∂P) / ENNReal.ofReal (t : ℝ)
  have test (f : C(ℝ, ℝ)) (hf : IsCompact (tsupport f))
      (hs : tsupport f ⊆ Iio c) :
      Tendsto (rate f) L (nhds (ENNReal.ofReal (∫ x, f x ∂μ))) := by
    have hh :=
      avram_p2_j_ui_original_compact_negative_test_real_rate X f
        f.continuous hf (hs.trans (Iio_subset_Iio hc0.le))
    have heq : (∫ x in Iio (0 : ℝ), f x ∂X.ν) = ∫ x, f x ∂μ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        measurableSet_Iio (Iio_subset_Iio hc0.le)
      intro x hx
      exact image_eq_zero_of_notMem_tsupport (fun h => hx.2 (hs h))
    rw [heq] at hh
    have H := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hh.comp hcoe)
    apply H.congr'
    filter_upwards [hpos] with t ht
    change ENNReal.ofReal
      ((∫ ω, f (X.X (Real.toNNReal (t : ℝ)) ω) ∂P) / (t : ℝ)) = _
    simp only [Real.toNNReal_coe, ENNReal.ofReal_div_of_pos ht, rate]

  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨K, hKI, hK, hrK⟩ :=
      measurableSet_Ioo.exists_lt_isCompact_of_ne_top
        (measure_ne_top μ (Ioo a b)) (hopen.symm ▸ hr)
    obtain ⟨f, hfK, hf, hfs, hf01⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_Ioo hKI
    have hfi : Integrable (fun x => f x) μ :=
      f.continuous.integrable_of_hasCompactSupport hf
    have hl : r < ENNReal.ofReal (∫ x, f x ∂μ) :=
      hrK.trans_le (hfi.measure_le_integral
        (.of_forall fun x => (hf01 x).1)
        (fun x hx => (hfK hx).symm.le))
    filter_upwards [(test f hf (hfs.trans hinner)).eventually_const_lt hl] with t ht
    apply ht.trans_le
    apply ENNReal.div_le_div_right
    apply integral_le_measure
    · exact fun ω _ => (hf01 (X.X t ω)).2
    · intro ω hω
      apply le_of_eq
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => hω (Ioo_subset_Icc_self (hfs h))
  · intro r hr
    have hrμ : μ (Icc a b) < r := hclosed.symm ▸ hr
    obtain ⟨U, hBU, hU, hUr⟩ :=
      isCompact_Icc.exists_isOpen_lt_of_lt r hrμ
    obtain ⟨f, hfB, hf, hfs, hf01⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen
        isCompact_Icc (hU.inter isOpen_Iio) (subset_inter hBU hband)
    have hu : ENNReal.ofReal (∫ x, f x ∂μ) < r := by
      apply lt_of_le_of_lt _ hUr
      apply integral_le_measure
      · exact fun x _ => (hf01 x).2
      · intro x hx
        apply le_of_eq
        apply image_eq_zero_of_notMem_tsupport
        exact fun h => hx (hfs h).1
    filter_upwards [(test f hf (hfs.trans inter_subset_right)).eventually_lt_const hu]
      with t ht
    apply lt_of_le_of_lt _ ht
    apply ENNReal.div_le_div_right
    have hfi :=
      avram_p2_j_ui_original_compact_test_integrable X t f f.continuous hf
    exact hfi.measure_le_integral
      (.of_forall fun ω => (hf01 (X.X t ω)).1)
      (fun ω hω => (hfB hω).symm.le)
