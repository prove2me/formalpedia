-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.finite_population_low_then_high_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:54:33.998248+00:00
-- url     : https://prove2.me/submissions/41b0a0a6-a303-4e39-a909-e98ae8fb63f7

import Theorems.hex_9f.hex_8a.Thm_Kyprianou_Ch10_LampertiRepair_terminal_deficit_observed_bands
import Theorems.hex_80.hex_34.Thm_Kyprianou_Ch10_LampertiRepair_first_history_witness_measure_bounds
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] {N : ℕ} (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (u : ℝ → Time → ℝ)
    (hLap : ∀ (x t q : Time), laplace Y x t q = expNegMass (u t q).toNNReal (x : Mass))
    (x U a e : Time) (τ : Fin N → Time) (hMon : Monotone τ)
    (hU : ∀ i, τ i ≤ U)
    (hBounds : ∀ i, (1/2 : Time) ≤ (u ((U-τ i : Time) : ℝ) 1).toNNReal ∧
      (u ((U-τ i : Time) : ℝ) 1).toNNReal ≤ 2) :
    ENNReal.ofReal (1-Real.exp (-((a : ℝ)/2))) *
      Y.law x {w | ∃ i j : Fin N, j < i ∧
        Y.process (τ j) w ≤ (e : Mass) ∧ (a : Mass) ≤ Y.process (τ i) w}
      ≤ ENNReal.ofReal (2*(e : ℝ)) := by
  let P := Y.law x
  letI : IsProbabilityMeasure P := Y.probability x
  let Q := P.withDensity (fun w => 1-expNegMass 1 (Y.process U w))
  let C := ENNReal.ofReal (2*(e : ℝ))
  let L := ENNReal.ofReal (1-Real.exp (-((a : ℝ)/2)))
  have hp := Kyprianou.Ch10.Grey.population_natural_past Y
  let F : Filtration (Fin N) m :=
    ⟨fun i => naturalPast Y (τ i), fun _ _ h => hp.1 (hMon h), fun i => hp.2.1 (τ i)⟩
  let E (i : Fin N) := {w | Y.process (τ i) w ≤ (e : Mass)}
  let B (i : Fin N) := (⋃ j : {j : Fin N // j < i}, E j.1) ∩
    {w | (a : Mass) ≤ Y.process (τ i) w}
  have hXi (i : Fin N) : Measurable[F i] (Y.process (τ i)) := hp.2.2 _ _ le_rfl
  have hE (i : Fin N) : MeasurableSet[F i] (E i) := measurableSet_le (hXi i) measurable_const
  have hB' (i : Fin N) : MeasurableSet[F i] (B i) :=
    (MeasurableSet.iUnion (fun (j : {j : Fin N // j < i}) => F.mono j.2.le _ (hE j.1))).inter
      (measurableSet_le measurable_const (hXi i))
  have hDef (i : Fin N) (A : Set Ω) (hA : MeasurableSet[F i] A) :
      ((∀ w ∈ A, Y.process (τ i) w ≤ (e : Mass)) → Q A ≤ C * P A) ∧
      ((∀ w ∈ A, (a : Mass) ≤ Y.process (τ i) w) → L * P A ≤ Q A) := by
    have H := Kyprianou.Ch10.LampertiRepair.terminal_deficit_observed_bands Y hB hM u hLap x (τ i) (U-τ i) a e A hA
      (hBounds i).1 (hBounds i).2
    simpa only [Q,C,L,P,add_tsub_cancel_of_le (hU i)] using H
  have hQU (A : Set Ω) (hA : MeasurableSet A) : Q A ≤ P A := by
    change (P.withDensity (fun w => 1-expNegMass 1 (Y.process U w))) A ≤ P A
    rw [withDensity_apply _ hA]
    calc
      _ ≤ ∫⁻ _ in A, (1 : Mass) ∂P := lintegral_mono (fun _ => tsub_le_self)
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ,one_mul]
  have hLow := (Kyprianou.Ch10.LampertiRepair.first_history_witness_measure_bounds P Q F E hE 0 C (fun i A hA hsub =>
    ⟨by simp, (hDef i A hA).1 (fun _ hw => hsub hw)⟩)).2
  have hHigh := (Kyprianou.Ch10.LampertiRepair.first_history_witness_measure_bounds P Q F B hB' L 1 (fun i A hA hsub =>
    ⟨(hDef i A hA).2 (fun _ hw => (hsub hw).2),by rw [one_mul]; exact hQU A (F.le i _ hA)⟩)).1
  have hInside : (⋃ i, B i) ⊆ ⋃ j, E j := by
    intro w hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    obtain ⟨j,hj⟩ := mem_iUnion.mp hi.1
    exact mem_iUnion.mpr ⟨j.1,hj⟩
  have hEq : (⋃ i, B i) = {w | ∃ i j : Fin N, j < i ∧
        Y.process (τ j) w ≤ (e : Mass) ∧ (a : Mass) ≤ Y.process (τ i) w} := by
    ext w
    constructor
    · intro hw
      obtain ⟨i,hi⟩ := mem_iUnion.mp hw
      obtain ⟨j,hj⟩ := mem_iUnion.mp hi.1
      exact ⟨i,j.1,j.2,hj,hi.2⟩
    · rintro ⟨i,j,hji,hj,hi⟩
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩,hi⟩
  rw [← hEq]
  exact ((hHigh.trans (measure_mono hInside)).trans hLow).trans
    (mul_le_of_le_one_right' ((measure_mono (subset_univ _)).trans_eq measure_univ))
