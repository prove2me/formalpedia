-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.whole_upper_killed_occupation_of_bounded_windows
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:47:03.888206+00:00
-- url     : https://prove2.me/submissions/cbcab459-b04d-45df-b8fb-bbe8abaf29c7

import Theorems.hex_07.hex_ac.Thm_Kyprianou_Ch10_Exercise102Repair_time_integrated_section_measures_tendsto_union
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.MonotoneConvergence

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch10


theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Levy.PositiveJumpPaths Ω)
    (hj : Measurable (fun p : Time × Ω => X.path p.1 p.2))
    (hτ : Measurable (Levy.firstStrictNegative X.path))
    (f : ℝ → Mass) (B : Set ℝ) (hB : MeasurableSet B)
    (hWin : ∀ R : ℝ, 0 ≤ R →
      (∫⁻ t : Time, P {w | (t : Mass) < Levy.firstStrictNegative X.path w ∧
        X.path t w ∈ B ∩ Icc (0 : ℝ) R} ∂positiveTimeLebesgue) =
      ∫⁻ y in B ∩ Icc (0 : ℝ) R, f y) :
    (∫⁻ t : Time, P {w | (t : Mass) < Levy.firstStrictNegative X.path w ∧
      X.path t w ∈ B} ∂positiveTimeLebesgue) =
    ∫⁻ y in B ∩ Ici (0 : ℝ), f y := by
  have hnon (t : Time) (w : Ω) (ht : (t : Mass) < Levy.firstStrictNegative X.path w) :
      0 ≤ X.path t w := by
    by_contra! h
    have hle : Levy.firstStrictNegative X.path w ≤ (t : Mass) :=
      sInf_le (show (t : Mass) ≠ ⊤ ∧ X.path (t : Mass).toNNReal w < 0 from
        ⟨ENNReal.coe_ne_top, by simpa only [ENNReal.toNNReal_coe] using h⟩)
    exact ht.not_ge hle
  let E := fun n : ℕ => B ∩ Icc (0 : ℝ) (n : ℝ)
  have hEm (n : ℕ) : MeasurableSet (E n) := hB.inter measurableSet_Icc
  have hEo : Monotone E := by
    intro n m hn y hy
    exact ⟨hy.1, hy.2.1, hy.2.2.trans (by exact_mod_cast hn)⟩
  have hEU : (⋃ n, E n) = B ∩ Ici (0 : ℝ) := by
    ext y
    simp only [mem_iUnion, E, mem_inter_iff, mem_Icc, mem_Ici]
    constructor
    · rintro ⟨n,hy,h0,-⟩
      exact ⟨hy,h0⟩
    · rintro ⟨hy,h0⟩
      obtain ⟨n,hn⟩ := exists_nat_gt y
      exact ⟨n,hy,h0,hn.le⟩
  let D := fun n : ℕ => {p : Time × Ω | (p.1 : Mass) <
    Levy.firstStrictNegative X.path p.2 ∧ X.path p.1 p.2 ∈ E n}
  let Dlim := {p : Time × Ω | (p.1 : Mass) < Levy.firstStrictNegative X.path p.2 ∧
    X.path p.1 p.2 ∈ B}
  have hDm (n : ℕ) : MeasurableSet (D n) :=
    (measurableSet_lt (ENNReal.continuous_coe.measurable.comp measurable_fst)
      (hτ.comp measurable_snd)).inter (hj (hEm n))
  have hDo : Monotone D := fun n m hn p hp => ⟨hp.1,hEo hn hp.2⟩
  have hDU : (⋃ n, D n) = Dlim := by
    ext p
    simp only [mem_iUnion, D, Dlim, mem_ofPred_eq]
    constructor
    · rintro ⟨n,ht,hE⟩
      exact ⟨ht,hE.1⟩
    · rintro ⟨ht,hB⟩
      have J : X.path p.1 p.2 ∈ ⋃ n, E n := by
        rw [hEU]
        exact ⟨hB,hnon p.1 p.2 ht⟩
      obtain ⟨n,hn⟩ := mem_iUnion.mp J
      exact ⟨n,ht,hn⟩
  have ht := Kyprianou.Ch10.Exercise102Repair.time_integrated_section_measures_tendsto_union positiveTimeLebesgue P
    D Dlim hDm hDo hDU
  let M := (volume : Measure ℝ).withDensity f
  have hs : Tendsto (fun n => M (E n)) atTop (𝓝 (M (B ∩ Ici (0 : ℝ)))) := by
    have H := tendsto_atTop_iSup (show Monotone (fun n => M (E n)) from
      fun _ _ h => measure_mono (hEo h))
    rw [← hEo.measure_iUnion (μ := M), hEU] at H
    exact H
  have hI (n : ℕ) : (∫⁻ t : Time, P {w | (t,w) ∈ D n} ∂positiveTimeLebesgue) =
      M (E n) := by
    rw [withDensity_apply _ (hEm n)]
    exact hWin _ (Nat.cast_nonneg _)
  simp_rw [hI] at ht
  simpa only [Dlim, mem_ofPred_eq, M, withDensity_apply _ (hB.inter measurableSet_Ici)] using tendsto_nhds_unique ht hs
