-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.residualGridTwoSidedTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:23:21.825621+00:00
-- url     : https://prove2.me/submissions/2f7040c1-ac8a-4539-8cdc-d58d4ae6d9e1

import Mathlib
import Theorems.hex_bd.hex_e5.Thm_Kyprianou_Ch06_WorkerC1_countableGridResidualMaximalBound
import Theorems.hex_1d.hex_63.Thm_ProbabilityTheory_integral_abs_le_sqrt_integral_sq
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (hF : Monotone F) (hLe : ∀ t, F t ≤ (inferInstance : MeasurableSpace Omega))
    (Z : NNReal → Omega → Real) (V : Omega → Real)
    (hZ : ∀ t, Measurable[F t] (Z t)) (hZi : ∀ t, Integrable (Z t) P)
    (hVm : Measurable V) (hVi : Integrable V P) (hVsq : Integrable (fun w => (V w)^2) P)
    (a e B : Real) (ha : 0 ≤ a) (he : a < e)
    (hB : (∫ w, (V w)^2 ∂P) ≤ B)
    (hEst : ∀ t E, MeasurableSet[F t] E →
      |∫ w in E, Z t w ∂P| ≤ (∫ w in E, |V w| ∂P) + a * P.real E)
    (samples : Nat → NNReal) :
    P {w | ∃ i : Nat, e < |Z (samples i) w|} ≤ ENNReal.ofReal (2 * Real.sqrt B / (e-a)) := by
  classical
  let E : Set Omega := {w | ∃ i : Nat, e < Z (samples i) w}
  let D : Set Omega := {w | ∃ i : Nat, e < -Z (samples i) w}
  have hI := (ProbabilityTheory.integral_abs_le_sqrt_integral_sq P V hVm hVsq).trans
    (Real.sqrt_le_sqrt hB)
  have hE := Kyprianou.Ch06.WorkerC1.countableGridResidualMaximalBound P F hF hLe
    Z V hZ hZi hVi a e ha he hEst samples
  have hEst' (t : NNReal) (A : Set Omega) (hA : MeasurableSet[F t] A) :
      |∫ w in A, -Z t w ∂P| ≤ (∫ w in A, |V w| ∂P) + a * P.real A := by
    rw [integral_neg,abs_neg]
    exact hEst t A hA
  have hD := Kyprianou.Ch06.WorkerC1.countableGridResidualMaximalBound P F hF hLe
    (fun t w => -Z t w) V (fun t => (hZ t).neg) (fun t => (hZi t).neg)
    hVi a e ha he hEst' samples
  have hEr : P.real E ≤ Real.sqrt B / (e-a) := by
    apply (le_div_iff₀ (sub_pos.mpr he)).mpr
    calc
      P.real E * (e-a) = (e-a) * P.real E := mul_comm _ _
      _ ≤ ∫ w, |V w| ∂P := hE
      _ ≤ _ := hI
  have hDr : P.real D ≤ Real.sqrt B / (e-a) := by
    apply (le_div_iff₀ (sub_pos.mpr he)).mpr
    calc
      P.real D * (e-a) = (e-a) * P.real D := mul_comm _ _
      _ ≤ ∫ w, |V w| ∂P := hD
      _ ≤ _ := hI
  have hbound (A : Set Omega) (hA : P.real A ≤ Real.sqrt B / (e-a)) :
      P A ≤ ENNReal.ofReal (Real.sqrt B / (e-a)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P A)]
    exact ENNReal.ofReal_le_ofReal hA
  have hEq : {w | ∃ i : Nat, e < |Z (samples i) w|} = E ∪ D := by
    ext w
    simp only [mem_setOf_eq,mem_union,E,D,lt_abs]
    constructor
    · rintro ⟨i,hi|hi⟩
      · exact Or.inl ⟨i,hi⟩
      · exact Or.inr ⟨i,by linarith⟩
    · rintro (⟨i,hi⟩|⟨i,hi⟩)
      · exact ⟨i,Or.inl hi⟩
      · exact ⟨i,Or.inr (by linarith)⟩
  rw [hEq]
  refine (measure_union_le E D).trans ((add_le_add (hbound E hEr) (hbound D hDr)).trans ?_)
  rw [← ENNReal.ofReal_add (div_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr he.le))
    (div_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr he.le))]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  rfl
