-- Prove2me | solution 1 for AvramDividend.Classical.postPaymentDividend_stieltjes_components_eq_dividendMeasure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:37:44.343131+00:00
-- url     : https://prove2.me/submissions/ab075afa-34ec-48fc-85d7-f334868e937f

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_9a.hex_eb.Def_StochLean_Analysis_PathVariation_Stieltjes_F002
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Map
import Definitions.hex_99.hex_ab.Def_SourceProof_82b057b5fc05c115d43ef115
import Theorems.hex_af.hex_01.Thm_AvramDividend_Classical_avram_gbB173_original_postpayment_dividend_locally_bounded_variation
import Theorems.hex_f7.hex_ee.Thm_AvramDividend_Classical_avram_wave3_03_dividendStrategy_rightLimit_monotone
import Theorems.hex_bb.hex_a8.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_rightContinuous
import Theorems.hex_f9.hex_21.Thm_AvramDividend_Classical_dividendMeasure_Ioc_rightLimit
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set StochLean
open scoped NNReal ENNReal Topology
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy F D) (ω : Ω) :
    let z : ℝ≥0 → ℝ := fun t => rightLimit D t ω
    ∃ (hv : LocallyBoundedVariationOn z univ)
      (hr : ∀ t, ContinuousWithinAt z (Ici t) t),
      Measure.map (fun t : ℝ≥0 => (t : ℝ))
        ((positiveVariationStieltjes z hv hr).measure.restrict (Ioi 0)) =
          (dividendMeasure D ω).restrict (Ioi 0) ∧
      (negativeVariationStieltjes z hv hr).measure = 0 := by
  dsimp only
  let z : ℝ≥0 → ℝ := fun t => rightLimit D t ω
  have hv : LocallyBoundedVariationOn z univ :=
    avram_gbB173_original_postpayment_dividend_locally_bounded_variation D hD ω
  have hr (t : ℝ≥0) : ContinuousWithinAt z (Ici t) t :=
    dividendStrategy_rightLimit_rightContinuous D hD ω t
  have hm : Monotone z := avram_wave3_03_dividendStrategy_rightLimit_monotone D hD ω
  have hV (t : ℝ≥0) : pathTotalVariation z t = z t - z 0 := by
    have h := (hm.monotoneOn univ).eVariationOn_eq
      (mem_univ (0 : ℝ≥0)) (mem_univ t)
    rw [univ_inter] at h
    rw [Prove2MeSourceProof.h_82b057b5fc05c115d43ef115, h]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr (hm (show (0 : ℝ≥0) ≤ t from zero_le)))
  have hp (t : ℝ≥0) : positiveVariationStieltjes z hv hr t = z t - z 0 := by
    change pathPositiveVariation z t = _
    unfold pathPositiveVariation
    rw [hV]
    ring
  have hn : negativeVariationStieltjes z hv hr = StieltjesFunction.const ℝ≥0 0 := by
    ext t
    change pathNegativeVariation z t = 0
    unfold pathNegativeVariation
    rw [hV]
    ring
  have hclip (a b : ℝ) :
      Ioc a b ∩ Ioi (0 : ℝ) = Ioc (a.toNNReal : ℝ) (b.toNNReal : ℝ) := by
    ext r
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi, Real.coe_toNNReal',
      max_lt_iff, le_max_iff]
    constructor
    · rintro ⟨⟨ha, hb⟩, h0⟩
      exact ⟨⟨ha, h0⟩, Or.inl hb⟩
    · rintro ⟨⟨ha, h0⟩, hb | hb⟩
      · exact ⟨⟨ha, hb⟩, h0⟩
      · exact False.elim (not_lt_of_ge hb h0)
  have hpre (a b : ℝ) :
      (fun t : ℝ≥0 => (t : ℝ)) ⁻¹' Ioc a b ∩ Ioi (0 : ℝ≥0) =
        Ioc a.toNNReal b.toNNReal := by
    ext t
    have h := Set.ext_iff.mp (hclip a b) (t : ℝ)
    simpa only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ioi,
      NNReal.coe_lt_coe, NNReal.coe_le_coe, NNReal.coe_zero, NNReal.coe_pos] using h
  have hμ (a b : ℝ) :
      (dividendMeasure D ω).restrict (Ioi 0) (Ioc a b) =
        ENNReal.ofReal (z b.toNNReal - z a.toNNReal) := by
    rw [Measure.restrict_apply measurableSet_Ioc, hclip]
    exact dividendMeasure_Ioc_rightLimit D hD ω a.toNNReal b.toNNReal
  have hmap (a b : ℝ) :
      Measure.map (fun t : ℝ≥0 => (t : ℝ))
        ((positiveVariationStieltjes z hv hr).measure.restrict (Ioi 0)) (Ioc a b) =
          ENNReal.ofReal (z b.toNNReal - z a.toNNReal) := by
    rw [Measure.map_apply measurable_coe_nnreal_real measurableSet_Ioc,
      Measure.restrict_apply (measurable_coe_nnreal_real measurableSet_Ioc),
      hpre, StieltjesFunction.measure_Ioc, hp, hp]
    congr 1
    ring
  refine ⟨hv, hr, ?_, ?_⟩
  · symm
    apply Measure.ext_of_Ioc' _ _
    · intro a b _
      rw [hμ]
      exact ENNReal.ofReal_ne_top
    · intro a b _
      rw [hμ, hmap]
  · rw [hn, StieltjesFunction.measure_const]
