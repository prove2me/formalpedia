-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.original_population_clock_stops_and_transports_compensator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T06:53:53.057097+00:00
-- url     : https://prove2.me/submissions/22093290-faf9-404f-819a-f88f2d585269

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_fe.hex_ba.Thm_Kyprianou_Ch10_LampertiRepair_clipped_operational_clock_has_signed_substitution

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

private theorem actual_population_occupation_agrees_with_a_clipped_primitive_before_exit
    {Ω : Type*} (Y : Time → Ω → Mass) (ω : Ω)
    (w : ℝ → ℝ≥0) (b : Time)
    (hw : ∀ a z : ℝ, IntervalIntegrable (fun r => (w r : ℝ)) volume a z)
    (hAgree : ∀ r ∈ Ioo (0 : ℝ) (b : ℝ), Y r.toNNReal ω = w r) :
    ∀ t : Time, t ≤ b →
      Clock.occupation Y ω t = ENNReal.ofReal (∫ r in 0..(t : ℝ), (w r : ℝ)) := by
  intro t ht
  change (∫⁻ r in Icc (0 : ℝ) (t : ℝ), Y r.toNNReal ω) =
    ENNReal.ofReal (∫ r in 0..(t : ℝ), (w r : ℝ))
  have hμ : (volume : Measure ℝ).restrict (Icc 0 (t : ℝ)) =
      volume.restrict (Ioo 0 (t : ℝ)) :=
    Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume)).symm
  calc
    _ = ∫⁻ r in Icc (0 : ℝ) (t : ℝ), (w r : ℝ≥0∞) := by
      rw [hμ]
      apply lintegral_congr_ae
      apply (ae_restrict_iff' measurableSet_Ioo).mpr
      exact Filter.Eventually.of_forall (fun r hr =>
        hAgree r ⟨hr.1, hr.2.trans_le (NNReal.coe_le_coe.mpr ht)⟩)
    _ = _ := by
      rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume)).symm,
        intervalIntegral.integral_of_le NNReal.zero_le_coe]
      have hfi := (hw 0 (t : ℝ)).1
      have hh := ofReal_integral_eq_lintegral_ofReal hfi
        (Filter.Eventually.of_forall (fun r => show 0 ≤ (w r : ℝ) from NNReal.zero_le_coe))
      simpa only [ENNReal.ofReal_coe_nnreal] using hh.symm

private theorem original_clock_inverse_equals_positive_clipped_inverse_before_exit
    (A C : Time → Mass) (u : Mass) (r b : Time)
    (hr : r < b) (hC : StrictMonoOn C (Iic b))
    (hAgree : ∀ t ≤ b, A t = C t)
    (hlevel : C r = u) :
    Clock.inverse A u = (r : Mass) := by
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro z hz
    obtain ⟨v,hv,hvz⟩ := exists_between (lt_min hz (ENNReal.coe_lt_coe.mpr hr))
    have hvb : v < (b : Mass) := hvz.trans_le (min_le_right _ _)
    have hvt : v ≠ ⊤ := ne_top_of_lt hvb
    have hv' : (v.toNNReal : Mass) = v := ENNReal.coe_toNNReal hvt
    have hrV : r < v.toNNReal := ENNReal.coe_lt_coe.mp (hv' ▸ hv)
    have hbV : v.toNNReal ≤ b := ENNReal.coe_le_coe.mp (hv' ▸ hvb.le)
    have hq : u < A v.toNNReal := by
      rw [hAgree _ hbV, ← hlevel]
      exact hC hr.le hbV hrV
    have H : Clock.inverse A u ≤ v :=
      sInf_le (show v ∈ {t : Mass | t ≠ ⊤ ∧ u < A t.toNNReal} from ⟨hvt,hq⟩)
    exact H.trans (hvz.trans_le (min_le_left _ _)).le
  · apply le_sInf
    intro v hv
    by_contra! h
    have hvt : v ≠ ⊤ := hv.1
    have hv' : (v.toNNReal : Mass) = v := ENNReal.coe_toNNReal hvt
    have hvr : v.toNNReal < r := ENNReal.coe_lt_coe.mp (hv' ▸ h)
    have hvb : v.toNNReal ≤ b := (hvr.trans hr).le
    have hc : A v.toNNReal < u := by
      rw [hAgree _ hvb, ← hlevel]
      exact hC hvb hr.le hvr
    exact hc.not_ge hv.2.le

private theorem original_clock_inverse_is_at_least_exit_after_exit_level
    (A C : Time → Mass) (u : Mass) (b : Time)
    (hC : MonotoneOn C (Iic b)) (hAgree : ∀ t ≤ b, A t = C t)
    (hlevel : C b ≤ u) :
    (b : Mass) ≤ Clock.inverse A u := by
  apply le_sInf
  intro v hv
  by_contra! h
  have hv' : (v.toNNReal : Mass) = v := ENNReal.coe_toNNReal hv.1
  have hvb : v.toNNReal ≤ b := ENNReal.coe_le_coe.mp (hv' ▸ h.le)
  have hc : A v.toNNReal ≤ u := by
    rw [hAgree _ hvb]
    exact (hC hvb (show b ∈ Iic b by simp) hvb).trans hlevel
  exact hv.2.not_ge hc

theorem solution
    {Ω : Type*} (Y : Time → Ω → Mass) (ω : Ω)
    (w : ℝ → ℝ≥0) (b : Time) (hw : Measurable w)
    (hi : ∀ a z : ℝ, IntervalIntegrable (fun r => (w r : ℝ)) volume a z)
    (δ : ℝ) (hδ : 0 < δ) (hpos : ∀ r, δ ≤ (w r : ℝ))
    (hAgree : ∀ r ∈ Ioo (0 : ℝ) (b : ℝ), Y r.toNNReal ω = w r) :
    ∃ inv : ℝ → ℝ, Measurable inv ∧
      (∀ t : Time, t ≤ b →
        Clock.occupation Y ω t = ENNReal.ofReal (∫ r in 0..(t : ℝ), (w r : ℝ))) ∧
      (∀ u : Time,
        min (Clock.inverse (Clock.occupation Y ω) (u : Mass)) (b : Mass) =
          ENNReal.ofReal (min (inv (u : ℝ)) (b : ℝ))) ∧
      (∀ (f : ℝ → ℝ) (_ : Measurable f) (t : Time) (_ : t ≤ b),
        (∫ r in Ioc 0 (t : ℝ), (Y r.toNNReal ω).toReal * f r) =
          ∫ v in Ioc 0 (∫ s in 0..(t : ℝ), (w s : ℝ)), f (inv v)) := by
  obtain ⟨inv,hmeas,hmono,hinv,hclock,hsubst⟩ :=
    Kyprianou.Ch10.LampertiRepair.clipped_operational_clock_has_signed_substitution
      w hw hi δ hδ hpos
  let c (r : ℝ) : ℝ := ∫ s in 0..r, (w s : ℝ)
  let C (r : Time) : Mass := ENNReal.ofReal (c r)
  have hc0 : c 0 = 0 := by simp [c]
  have hc : StrictMono c := fun x y hxy =>
    lt_of_not_ge fun hn => hxy.not_ge (by
      have H := hmono.monotone hn
      simpa only [c,hinv] using H)
  have hac : ∀ t : Time, t ≤ b → Clock.occupation Y ω t = C t :=
    actual_population_occupation_agrees_with_a_clipped_primitive_before_exit Y ω w b hi hAgree
  have hcNonneg (r : Time) : 0 ≤ c r := hc0 ▸ hc.monotone NNReal.zero_le_coe
  have hC : StrictMono C := fun x y hxy => ENNReal.ofReal_lt_ofReal_iff'.mpr
    ⟨(hc (NNReal.coe_lt_coe.mpr hxy)), (hc0 ▸ hc (show (0:ℝ) < y from
      NNReal.coe_pos.mpr (zero_le.trans_lt hxy)))⟩
  refine ⟨inv,hmeas,hac,?_,?_⟩
  · intro u
    by_cases hub : (u : ℝ) < c b
    · have hI0 : inv 0 = 0 := by simpa using hinv 0
      have hr0 : 0 ≤ inv u := hI0 ▸ hmono.monotone NNReal.zero_le_coe
      let r : Time := Real.toNNReal (inv u)
      have hr : (r : ℝ) = inv u := Real.coe_toNNReal _ hr0
      have hRb : r < b := NNReal.coe_lt_coe.mp (hr.symm ▸ (by
        have H := hmono hub
        simpa only [c,hinv] using H : inv (u : ℝ) < (b : ℝ)))
      have hlevel : C r = u := by
        change ENNReal.ofReal (c r) = u
        have hclock' : c (inv (u : ℝ)) = u := hclock _
        rw [hr, hclock']
        exact ENNReal.ofReal_coe_nnreal
      have H := original_clock_inverse_equals_positive_clipped_inverse_before_exit
        (Clock.occupation Y ω) C (u : Mass) r b hRb (hC.strictMonoOn _) hac hlevel
      rw [H, min_eq_left (ENNReal.coe_le_coe.mpr hRb.le), min_eq_left (hr ▸ NNReal.coe_le_coe.mpr hRb.le)]
      rw [← hr]
      exact ENNReal.ofReal_coe_nnreal.symm
    · have hu : c b ≤ (u : ℝ) := le_of_not_gt hub
      have hB : (b : ℝ) ≤ inv u := by
        have H := hmono.monotone hu
        simpa only [c,hinv] using H
      have H := original_clock_inverse_is_at_least_exit_after_exit_level
        (Clock.occupation Y ω) C (u : Mass) b (hC.monotone.monotoneOn _) hac
        (by simpa only [C,ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hu)
      rw [min_eq_right H, min_eq_right hB]
      exact ENNReal.ofReal_coe_nnreal.symm
  · intro f hf t ht
    calc
      _ = ∫ r in Ioc 0 (t : ℝ), (w r : ℝ) * f r := by
        rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)).symm]
        apply integral_congr_ae
        apply (ae_restrict_iff' measurableSet_Ioo).mpr
        refine Filter.Eventually.of_forall (fun r hr => ?_)
        change (Y r.toNNReal ω).toReal * f r = (w r : ℝ) * f r
        rw [hAgree r ⟨hr.1, hr.2.trans_le (NNReal.coe_le_coe.mpr ht)⟩, ENNReal.coe_toReal]
      _ = _ := hsubst f hf (t : ℝ) NNReal.zero_le_coe
