-- Prove2me | solution 1 for Noba2018.Periodic.observation_stopped_history
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:51:57.826515+00:00
-- url     : https://prove2.me/submissions/17291819-17bd-4433-81ab-b835fc1ae7c3

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_43.hex_f8.Thm_Noba2018_Periodic_observation_clipped_section_measurable
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false
open Noba2018.Periodic

/-- A finite stopping-time random variable is measurable in the stopped
sigma algebra if its value before each deterministic time has a measurable
clipped version there. -/
private theorem finite_stopped_measurable_of_clipped_versions
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {𝓕 : Filtration ℝ≥0 mΩ} (T : Ω → ℝ≥0)
    (hT : IsStoppingTime 𝓕 (fun ω => (T ω : ℝ≥0∞)))
    (Y : Ω → E) (C : ℝ≥0 → Ω → E)
    (hC : ∀ t, Measurable[𝓕 t] (C t))
    (hEq : ∀ t ω, T ω ≤ t → Y ω = C t ω) :
    Measurable[hT.measurableSpace] Y := by
  intro B hB
  have hc (t : ℝ≥0) : {ω | (T ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = {ω | T ω ≤ t} :=
    Set.ext fun ω => WithTop.coe_le_coe
  have hs (t : ℝ≥0) : MeasurableSet[𝓕 t] (Y ⁻¹' B ∩ {ω | T ω ≤ t}) := by
    have H : Y ⁻¹' B ∩ {ω | T ω ≤ t} = C t ⁻¹' B ∩ {ω | T ω ≤ t} := by
      ext ω
      simp only [mem_preimage,mem_inter_iff,mem_ofPred_eq]
      by_cases h : T ω ≤ t
      · simp [h,hEq t ω h]
      · simp [h]
    rw [H]
    have h' := hT t
    change MeasurableSet[𝓕 t] {ω | (T ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} at h'
    rw [hc] at h'
    exact (hC t hB).inter h'
  refine ⟨?_,fun t => ?_⟩
  swap
  · change MeasurableSet[𝓕 t] (Y ⁻¹' B ∩ {ω | (T ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)})
    rw [hc]
    exact hs t
  have H : Y ⁻¹' B = ⋃ n : ℕ, Y ⁻¹' B ∩ {ω | T ω ≤ (n : ℝ≥0)} := by
    ext ω
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨n,hn⟩ := exists_nat_ge (T ω)
      exact ⟨n,h,hn⟩
    · rintro ⟨_,h,_⟩
      exact h
  rw [H]
  exact MeasurableSet.iUnion fun n => (le_iSup 𝓕 (n : ℝ≥0)) _ (hs _)

/-- Time, actual reserve before the first payment, and the closed survival
flag are known in the sigma algebra at the actual observation. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (T : ℕ → Ω → ℝ≥0) (hstop : ∀ n t, MeasurableSet[𝓕 t] {ω | T n ω ≤ t})
    (n : ℕ) (x : ℝ) (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime 𝓕 τ)
    (hTn : IsStoppingTime 𝓕 (fun ω => (T n ω : ℝ≥0∞))) :
    Measurable[hTn.measurableSpace] (fun ω =>
      (T n ω, x+L.X (T n ω) ω, if (T n ω : ℝ≥0∞) ≤ τ ω then true else false)) := by
  have ht (t : ℝ≥0) : Measurable[𝓕 t] (fun ω => min (T n ω) t) := by
    refine measurable_of_Iic fun y => ?_
    by_cases h : t ≤ y
    · have he : (fun ω => min (T n ω) t) ⁻¹' Iic y = univ := eq_univ_of_forall fun ω =>
        (min_le_right (T n ω) t).trans h
      rw [he]
      exact MeasurableSet.univ
    · have he : (fun ω => min (T n ω) t) ⁻¹' Iic y = {ω | T n ω ≤ y} := by
        ext ω
        simp [h]
      rw [he]
      exact 𝓕.mono (le_of_not_ge h) _ (hstop n y)
  have ht' : Measurable[hTn.measurableSpace] (T n) :=
    finite_stopped_measurable_of_clipped_versions _ hTn _ _ ht
      (fun t ω h => (min_eq_left h).symm)
  have hX : Measurable[hTn.measurableSpace] (fun ω => L.X (T n ω) ω) :=
    finite_stopped_measurable_of_clipped_versions _ hTn _ _
      (observation_clipped_section_measurable L T hstop n)
      (fun t ω h => by rw [min_eq_left h])
  have hSurv : Measurable[hTn.measurableSpace]
      (fun ω => if (T n ω : ℝ≥0∞) ≤ τ ω then true else false) :=
    Measurable.ite (hTn.measurableSet_le_stopping_time hτ) measurable_const measurable_const
  exact ht'.prodMk ((measurable_const.add hX).prodMk hSurv)
