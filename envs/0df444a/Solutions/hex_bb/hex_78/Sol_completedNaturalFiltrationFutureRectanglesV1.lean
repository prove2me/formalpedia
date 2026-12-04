-- Prove2me | solution 1 for completedNaturalFiltrationFutureRectanglesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:15:51.151153+00:00
-- url     : https://prove2.me/submissions/066ccd41-418e-4711-bce4-4722ca30575b

import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t = 0 then 0 else X t w) F) :
    ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (D : Set Omega),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] D →
      P {w | w ∈ D ∧ (∀ i : Fin k, X (s+times i) w-X s w ∈ A i)} =
        P D * P {w | ∀ i : Fin k, X (times i) w ∈ A i} := by
  classical
  intro s k times A D hA hD
  let Y : NNReal → Omega → Real := fun t w => if t = 0 then 0 else X t w
  have hY := Bridges.realLevySourceToPublished P X hX
  have hEq := Bridges.genericZeroNormalisation P X hX.2.1
  have hYm (u : NNReal) : Measurable (Y u) := by
    by_cases hu : u = 0 <;> simp [Y,hu,hX.1 u]
  let tau : Omega → WithTop NNReal := fun _ => s
  have hTau : IsStoppingTime F tau := by
    intro t
    by_cases ht : s ≤ t <;> simp [tau,ht]
  have hStopped (t : NNReal) : MeasurableSet[F t] (D ∩ {w | tau w ≤ (t : WithTop NNReal)}) := by
    by_cases ht : s ≤ t
    · simpa only [tau,WithTop.coe_le_coe,ht,setOf_true,inter_univ] using (F.mono ht) _ hD
    · simp only [tau,WithTop.coe_le_coe,ht,setOf_false,inter_empty,MeasurableSet.empty]
  have hLaw := Kyprianou.Ch03.strongMarkovAtExtendedStoppingTime P F Y hY hNatural
    tau hTau (fun _ => s) (fun _ _ => rfl) D hStopped
  let I := D.indicator (fun _ : Omega => (1 : Real))
  let V (w : Omega) (t : NNReal) := Y (s+t) w - Y s w
  let Z (w : Omega) (t : NNReal) := Y t w
  let E : Set (NNReal → Real) := {x | ∀ i : Fin k, x (times i) ∈ A i}
  have hE : MeasurableSet E := by
    rw [show E = ⋂ i : Fin k, (fun x : NNReal → Real => x (times i)) ⁻¹' A i from by ext x; simp [E]]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply (times i)) (hA i)
  have hI : Measurable I := measurable_const.indicator (F.le s _ hD)
  have hV : Measurable V := measurable_pi_lambda _ fun t => (hYm (s+t)).sub (hYm s)
  have hZ : Measurable Z := measurable_pi_lambda _ hYm
  have hIpre : I ⁻¹' ({1} : Set Real) = D := by
    ext w
    by_cases hw : w ∈ D <;> simp [I,hw]
  have ht : {w | tau w ≠ ⊤} = (univ : Set Omega) := by ext w; exact iff_of_true WithTop.coe_ne_top trivial
  simp only [bne_iff_ne,ht,Measure.restrict_univ] at hLaw
  change Measure.map (fun w => (I w,V w)) P = (Measure.map I P).prod (Measure.map Z P) at hLaw
  have hRect := congrArg (fun M : Measure (Real × (NNReal → Real)) => M (({1} : Set Real) ×ˢ E)) hLaw
  rw [Measure.map_apply (hI.prodMk hV) ((measurableSet_singleton 1).prod hE),
    Measure.prod_prod,Measure.map_apply hI (measurableSet_singleton 1),hIpre,Measure.map_apply hZ hE] at hRect
  have hL : (fun w => (I w,V w)) ⁻¹' (({1} : Set Real) ×ˢ E) =ᵐ[P]
      {w | w ∈ D ∧ ∀ i : Fin k, X (s+times i) w-X s w ∈ A i} := by
    filter_upwards [hEq] with w hw
    apply propext
    change (I w ∈ ({1} : Set Real) ∧ ∀ i : Fin k, Y (s+times i) w - Y s w ∈ A i) ↔
      (w ∈ D ∧ ∀ i : Fin k, X (s+times i) w-X s w ∈ A i)
    rw [show (I w ∈ ({1} : Set Real)) ↔ w ∈ D from Set.ext_iff.mp hIpre w]
    have hz (u : NNReal) : Y u w = X u w := hw u
    simp only [hz]
  have hR : Z ⁻¹' E =ᵐ[P] {w | ∀ i : Fin k, X (times i) w ∈ A i} := by
    filter_upwards [hEq] with w hw
    apply propext
    change (∀ i : Fin k, Y (times i) w ∈ A i) ↔
      (∀ i : Fin k, X (times i) w ∈ A i)
    have hz (u : NNReal) : Y u w = X u w := hw u
    simp only [hz]
  rw [measure_congr hL,measure_congr hR] at hRect
  exact hRect
