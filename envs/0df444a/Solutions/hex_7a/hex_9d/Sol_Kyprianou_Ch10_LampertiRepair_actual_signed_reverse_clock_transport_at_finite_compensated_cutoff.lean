-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_signed_reverse_clock_transport_at_finite_compensated_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:12:42.892359+00:00
-- url     : https://prove2.me/submissions/c733bf20-aaeb-4cb3-b4f9-08b4289685fd

import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
import Theorems.hex_1a.hex_0d.Thm_Kyprianou_Ch10_LampertiRepair_branching_generator_kernel_continuous_bounded
import Theorems.hex_8d.hex_2f.Thm_Kyprianou_Ch10_LampertiRepair_finite_band_population_supplies_clipped_positive_weight
import Theorems.hex_05.hex_0a.Thm_Kyprianou_Ch10_LampertiRepair_signed_population_compensator_as_true_stopped_reverse_clock
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch10_LampertiRepair_reverse_clock_compensator_uses_extended_laplace_kernel
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_d7.hex_6b.Thm_Kyprianou_Ch10_LampertiRepair_occupation_strict_level_detected_at_earlier_physical_time
import Theorems.hex_9b.hex_f0.Thm_Kyprianou_Ch10_LampertiRepair_signed_compensator_transport_extends_to_finite_endpoint

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω) (b : Time)
    (hY : Measurable (fun t : Time => Y t w)) (hFin : Clock.occupation Y w b ≠ ⊤)
    (q : Time) (hq : 0 < q) (c : ℝ)
    (hBand : ∀ t < b, ∃ d D : Time, 0 < d ∧ d ≤ D ∧
      ∀ s ≤ t, (d : Mass) ≤ Y s w ∧ Y s w ≤ (D : Mass)) :
    (∫ r in Ioc (0 : ℝ) (b : ℝ), (Y r.toNNReal w).toReal *
        (c * Real.exp (-((q : ℝ)*(Y r.toNNReal w).toReal)))) =
      c * ∫ s in Ioc (0 : ℝ) (Clock.occupation Y w b).toReal,
        (expNegMass q (Y (Clock.inverse (Clock.occupation Y w) (ENNReal.ofReal s)).toNNReal w)).toReal := by
  let A := Clock.occupation Y w
  let F (z : Mass) := (expNegMass q z).toReal
  let G (t : ℝ) := c * Real.exp (-((q : ℝ)*(Y t.toNNReal w).toReal))
  let f (r : ℝ) := (Y r.toNNReal w).toReal * G r
  let g (s : ℝ) := c * F (Y (Clock.inverse A (ENNReal.ofReal s)).toNNReal w)
  have hY' : Measurable (fun r : ℝ => Y r.toNNReal w) := hY.comp measurable_real_toNNReal
  have hG : Measurable G :=
    (Real.continuous_exp.measurable.comp (hY'.ennreal_toReal.const_mul (q : ℝ)).neg).const_mul c
  have hF : Continuous F := (Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous q hq).2
  have hM : Monotone (Clock.inverse A) := by
    intro u v huv
    exact sInf_le_sInf (fun _ hx => ⟨hx.1,huv.trans_lt hx.2⟩)
  have hgm : Measurable g :=
    (hF.measurable.comp (hY.comp (ENNReal.measurable_toNNReal.comp
      (hM.measurable.comp ENNReal.measurable_ofReal)))).const_mul c
  have hfM : Measurable f := hY'.ennreal_toReal.mul hG
  have hfB : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C := by
    obtain ⟨_,C,hC⟩ := Kyprianou.Ch10.LampertiRepair.branching_generator_kernel_continuous_bounded
      c (q : ℝ) (NNReal.coe_pos.mpr hq)
    refine ⟨C,fun r => ?_⟩
    convert hC (Y r.toNNReal w) using 2
    dsimp [f,G]
    ring
  have hF1 (z : Mass) : ‖F z‖ ≤ 1 := by
    rw [show ‖F z‖ = F z from Real.norm_of_nonneg ENNReal.toReal_nonneg]
    by_cases hz : z = ⊤
    · simp [F,expNegMass,hz]
    simp only [F,expNegMass,hz,if_false,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg q.coe_nonneg ENNReal.toReal_nonneg))
  have hLoc (k : ℝ → ℝ) (hk : Measurable k) (B : ℝ) (hB : ∀ r, ‖k r‖ ≤ B) :
      ∀ a z : ℝ, IntervalIntegrable k volume a z := by
    intro a z
    apply IntegrableOn.intervalIntegrable
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIcc a z)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_uIcc.measure_lt_top⟩
    exact Integrable.of_bound hk.aestronglyMeasurable B (Eventually.of_forall hB)
  obtain ⟨C,hC⟩ := hfB
  have hfi := hLoc f hfM C hC
  have hgi := hLoc g hgm |c| (fun r => by
    dsimp only [g]
    rw [norm_mul,Real.norm_eq_abs c]
    exact mul_le_of_le_one_right (abs_nonneg _) (hF1 _))
  have hT (t : Time) (ht : t < b) :
      (∫ r in Ioc 0 (t : ℝ), f r) = ∫ s in Ioc 0 (A t).toReal, g s := by
    obtain ⟨d,D,hd,hdD,hB⟩ := hBand t ht
    obtain ⟨clip,hc,hi,hC',hEq⟩ :=
      Kyprianou.Ch10.LampertiRepair.finite_band_population_supplies_clipped_positive_weight
        (fun t => Y t w) hY d D hd hdD
    have hAgree : ∀ r ∈ Ioo (0 : ℝ) (t : ℝ), Y r.toNNReal w = clip r := by
      intro r hr
      have hh := hB _ (Real.toNNReal_le_iff_le_coe.mpr hr.2.le)
      exact (hEq r hh.1 hh.2).symm
    have hδ : ∀ r, (d : ℝ) ≤ clip r := fun r => NNReal.coe_le_coe.mpr (hC' r).1
    have hR := Kyprianou.Ch10.LampertiRepair.signed_population_compensator_as_true_stopped_reverse_clock
      Y w clip t hc hi d (NNReal.coe_pos.mpr hd) hδ hAgree G hG t le_rfl
    have hab : A t ≤ A b :=
      lintegral_mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht.le))
    have htFin : A t ≠ ⊤ := ne_top_of_le_ne_top hFin hab
    have hNorm := Kyprianou.Ch10.LampertiRepair.reverse_clock_compensator_uses_extended_laplace_kernel
      Y w clip t hc hi d (NNReal.coe_pos.mpr hd) hδ hAgree q (A t).toNNReal c
    dsimp only at hNorm
    rw [ENNReal.coe_toNNReal htFin,min_self] at hNorm
    rw [← integral_const_mul] at hNorm
    calc
      _ = ∫ s in Ioc 0 (A t).toReal, G (min (Clock.inverse A (ENNReal.ofReal s)) (t : Mass)).toReal := hR
      _ = ∫ s in Ioc 0 (A t).toReal, c * F (Y (min (Clock.inverse A (ENNReal.ofReal s)) (t : Mass)).toNNReal w) := by
        simpa only [G,F,ENNReal.toReal,Real.toNNReal_coe] using hNorm
      _ = _ := by
        rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)).symm]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        have hLow : ENNReal.ofReal s < A t := by
          rw [← ENNReal.ofReal_toReal htFin]
          exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨hs.2,hs.1.trans hs.2⟩
        obtain ⟨v,hv,hBv⟩ := Kyprianou.Ch10.LampertiRepair.occupation_strict_level_detected_at_earlier_physical_time Y w (ENNReal.ofReal s) t hLow
        have hCut : Clock.inverse A (ENNReal.ofReal s) ≤ (t : Mass) :=
          (sInf_le (show (v : Mass) ∈ {r : Mass | r ≠ ⊤ ∧ ENNReal.ofReal s < A r.toNNReal} from
            ⟨ENNReal.coe_ne_top,by simpa only [ENNReal.toNNReal_coe] using hBv⟩)).trans
            (ENNReal.coe_le_coe.mpr hv.le)
        simp only [g,min_eq_left hCut]
  rw [← integral_const_mul]
  exact Kyprianou.Ch10.LampertiRepair.signed_compensator_transport_extends_to_finite_endpoint Y w b hFin f g hfi hgi hT
