-- Prove2me | solution 1 for Mata2024.Bridges.deterministicShiftPastIndependent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:50:58.69392+00:00
-- url     : https://prove2.me/submissions/cf048677-97ff-4858-9e93-cb477938f707

import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_c0.hex_07.Thm_Mata2024_Bridges_deterministicShiftWholeLaw
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology ProbabilityTheory
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (s : ℝ≥0)
    (A : Ω→ℝ) (hA : Measurable[F s] A) :
    A ⟂ᵢ[P] (fun ω (u : ℝ≥0) => M.X (s+u) ω-M.X s ω) := by
  let τ : Ω → WithTop ℝ≥0 := fun _ => s
  let Y (ω : Ω) (u : ℝ≥0) := M.X (s+u) ω-M.X s ω
  have hmY : Measurable Y := measurable_pi_lambda _ (fun u =>
    ((M.adapted (s+u)).mono (F.le _) le_rfl).sub ((M.adapted s).mono (F.le _) le_rfl))
  have hτ : IsStoppingTime F τ := by
    intro t
    by_cases h : s ≤ t
    · have he : {ω : Ω | τ ω ≤ (t : WithTop ℝ≥0)} = univ :=
        eq_univ_of_forall (fun _ => WithTop.coe_le_coe.mpr h)
      rw [he]
      exact @MeasurableSet.univ _ (F t)
    · have he : {ω : Ω | τ ω ≤ (t : WithTop ℝ≥0)} = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun _ hh => h (WithTop.coe_le_coe.mp hh))
      rw [he]
      exact @MeasurableSet.empty _ (F t)
  have he : {ω : Ω | (τ ω != ⊤) = true} = univ :=
    eq_univ_of_forall (fun _ => by exact bne_iff_ne.mpr WithTop.coe_ne_top)
  apply (indepFun_iff_measure_inter_preimage_eq_mul).mpr
  intro B C hB hC
  let D := A ⁻¹' B
  have hmD : MeasurableSet[F s] D := hA hB
  have H := Kyprianou.Ch03.strongMarkovAtExtendedStoppingTime P F M.X M.levy M.natural
    τ hτ (fun _ => s) (fun _ _ => rfl) D (by
      intro t
      by_cases h : s≤t
      · have he : {ω : Ω | τ ω ≤ (t : WithTop ℝ≥0)} = univ :=
          eq_univ_of_forall (fun _ => WithTop.coe_le_coe.mpr h)
        rw [he]; change MeasurableSet[F t] (D ∩ univ); rw [inter_univ]
        exact F.mono h D hmD
      · have he : {ω : Ω | τ ω ≤ (t : WithTop ℝ≥0)} = ∅ :=
          eq_empty_iff_forall_notMem.mpr (fun _ hh => h (WithTop.coe_le_coe.mp hh))
        rw [he]; change MeasurableSet[F t] (D ∩ ∅); rw [inter_empty]
        exact @MeasurableSet.empty _ (F t))
  rw [he,Measure.restrict_univ,← Mata2024.Bridges.deterministicShiftWholeLaw M s] at H
  let I : Ω→ℝ := D.indicator (fun _ => 1)
  have hmI : Measurable I := measurable_const.indicator (F.le s D hmD)
  have hEq : I ⁻¹' ({1}:Set ℝ) = D := by ext ω; by_cases h : ω ∈ D <;> simp [I,h]
  have hI : I ⟂ᵢ[P] Y := (indepFun_iff_map_prod_eq_prod_map_map hmI.aemeasurable hmY.aemeasurable).mpr H
  have hh := (indepFun_iff_measure_inter_preimage_eq_mul.mp hI) ({1}:Set ℝ) C (measurableSet_singleton _) hC
  simpa only [hEq,D,Y] using hh
