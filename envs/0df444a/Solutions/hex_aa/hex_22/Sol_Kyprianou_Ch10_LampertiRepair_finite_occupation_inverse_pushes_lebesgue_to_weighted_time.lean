-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.finite_occupation_inverse_pushes_lebesgue_to_weighted_time
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:57:22.12966+00:00
-- url     : https://prove2.me/submissions/c6e79207-cdb4-4aea-8313-a6bee233925a

import Theorems.hex_ee.hex_b1.Thm_Kyprianou_Ch10_LampertiRepair_inverse_strictly_before_cutoff_iff_level_below_occupation
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    (Y : Time → Unit → Mass) (b : Time) (hb : Clock.occupation Y () b ≠ ⊤) :
    let A := Clock.occupation Y ()
    let g (s : ℝ) :=
      (min (Clock.inverse A (ENNReal.ofReal s)) (b : Mass)).toReal
    ((volume : Measure ℝ).restrict (Ioc 0 (A b).toReal)).map g =
      ((volume : Measure ℝ).withDensity (fun r => Y (Real.toNNReal r) ())).restrict
        (Ioc 0 (b : ℝ)) := by
  let A := Clock.occupation Y ()
  let B := (A b).toReal
  let v : Measure ℝ := volume
  let ν := v.restrict (Ioc 0 B)
  let μ := (v.withDensity (fun r => Y (Real.toNNReal r) ())).restrict (Ioc 0 (b : ℝ))
  let g (s : ℝ) := (min (Clock.inverse A (ENNReal.ofReal s)) (b : Mass)).toReal
  change ν.map g = μ
  have hMon : Monotone A := fun _ _ ht =>
    lintegral_mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
  have hgM : Measurable g := by
    have H : Monotone (Clock.inverse A) := fun _ _ hst =>
      sInf_le_sInf (fun _ hz => ⟨hz.1,hst.trans_lt hz.2⟩)
    exact ENNReal.measurable_toReal.comp
      ((H.measurable.comp ENNReal.measurable_ofReal).min measurable_const)
  have hgB (s : ℝ) : g s ≤ (b : ℝ) := by
    simpa [g] using ENNReal.toReal_mono ENNReal.coe_ne_top
      (min_le_right (Clock.inverse A (ENNReal.ofReal s)) (b : Mass))
  have hg0 (s : ℝ) : 0 ≤ g s := ENNReal.toReal_nonneg
  have hNorm : ν Set.univ = A b := by
    dsimp [ν,v,B]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc,sub_zero,ENNReal.ofReal_toReal hb]
  have hNormR : μ Set.univ = A b := by
    dsimp [μ,A]
    rw [Measure.restrict_apply_univ,withDensity_apply _ measurableSet_Ioc,
      Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := v))]
    rfl
  have hMapNorm : (ν.map g) univ = A b := by
    rw [Measure.map_apply hgM MeasurableSet.univ, preimage_univ,hNorm]
  letI : IsFiniteMeasure (ν.map g) := ⟨by rw [hMapNorm]; exact lt_top_iff_ne_top.mpr hb⟩
  letI : IsFiniteMeasure μ := ⟨by rw [hNormR]; exact lt_top_iff_ne_top.mpr hb⟩
  suffices H : ∀ r : ℝ, (ν.map g) (Iio r) = μ (Iio r) by
    apply Measure.ext_of_Ici
    intro r
    rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top (ν.map g) _),
      measure_compl measurableSet_Iio (measure_ne_top μ _),
      hMapNorm,hNormR,H r]
  intro r
  rw [Measure.map_apply hgM measurableSet_Iio]
  change ν {s | g s < r} = μ (Iio r)
  by_cases hr0 : r ≤ 0
  · have hEmpty : {s | g s < r} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun s hs => (not_lt_of_ge (hr0.trans (hg0 s))) hs
    have hDis : Iio r ∩ Ioc (0 : ℝ) (b : ℝ) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      exact (not_lt_of_ge (hr0.trans hs.2.1.le)) hs.1
    rw [hEmpty,measure_empty]
    unfold μ
    rw [Measure.restrict_apply measurableSet_Iio,hDis,measure_empty]
  · have hrp : 0 < r := lt_of_not_ge hr0
    by_cases hrB : (b : ℝ) < r
    · have hAll : {s | g s < r} = univ := eq_univ_of_forall (fun s => (hgB s).trans_lt hrB)
      have hDis : Iio r ∩ Ioc (0 : ℝ) (b : ℝ) = Ioc 0 (b : ℝ) :=
        inter_eq_right.mpr (fun z hz => hz.2.trans_lt hrB)
      rw [hAll,hNorm,← hNormR]
      unfold μ
      rw [Measure.restrict_apply_univ,Measure.restrict_apply measurableSet_Iio,hDis]
    · let t : Time := ⟨r, hrp.le⟩
      have htB : t ≤ b := NNReal.coe_le_coe.mp (le_of_not_gt hrB)
      have hrcoe : (t : ℝ) = r := rfl
      have htFin : A t ≠ ⊤ := ne_top_of_le_ne_top hb (hMon htB)
      have hSet : {s | g s < r} ∩ Ioc 0 B = Ioo 0 (A t).toReal := by
        ext s
        change (g s < r ∧ 0 < s ∧ s ≤ B) ↔ 0 < s ∧ s < (A t).toReal
        have hg (h : 0 < s) : g s < r ↔ s < (A t).toReal := by
          let z := min (Clock.inverse A (ENNReal.ofReal s)) (b : Mass)
          have hz : z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
          have hzt : g s < r ↔ z < (t : Mass) := by
            change z.toReal < (t : ℝ) ↔ z < (t : Mass)
            exact ENNReal.toReal_lt_toReal hz ENNReal.coe_ne_top
          rw [hzt]
          change min (Clock.inverse A (ENNReal.ofReal s)) (b : Mass) < (t : Mass) ↔ _
          rw [min_lt_iff, or_iff_left (not_lt_of_ge (ENNReal.coe_le_coe.mpr htB)),Kyprianou.Ch10.LampertiRepair.inverse_strictly_before_cutoff_iff_level_below_occupation]
          change ENNReal.ofReal s < A t ↔ s < (A t).toReal
          nth_rw 1 [← ENNReal.ofReal_toReal htFin]
          exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg h.le
        constructor
        · rintro ⟨h₁,h₂,_⟩
          exact ⟨h₂,(hg h₂).mp h₁⟩
        · rintro ⟨h₁,h₂⟩
          exact ⟨(hg h₁).mpr h₂,h₁,h₂.le.trans (ENNReal.toReal_mono hb (hMon htB))⟩
      have hCut : Iio r ∩ Ioc (0 : ℝ) (b : ℝ) = Ioo 0 r := by
        ext s
        exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans (le_of_not_gt hrB)⟩⟩
      have hsM : MeasurableSet {s | g s < r} := measurableSet_lt hgM measurable_const
      unfold ν μ
      rw [Measure.restrict_apply hsM,hSet,Real.volume_Ioo,sub_zero,ENNReal.ofReal_toReal htFin,
        Measure.restrict_apply measurableSet_Iio,hCut,withDensity_apply _ measurableSet_Ioo,
        Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := v))]
      rfl
