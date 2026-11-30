-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.canonicalDelayedContactOnCompleteSpace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:50:25.08113+00:00
-- url     : https://prove2.me/submissions/f8c656c7-151f-4475-9756-205c21c541bd

import Theorems.hex_ea.hex_14.Thm_Kyprianou_Ch06_WorkerC1_canonicalDelayedContactFormula
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_57.hex_3f.Thm_Kyprianou_Ch03_snlCommonVersionFiltrationFieldsV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (a : NNReal) (D0 : Set NNReal) (hD0c : D0.Countable) (hD0d : Dense D0)
    (hD00 : (0 : NNReal) ∈ D0) :
    let C : Omega → WithTop NNReal := fun w => sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | a ≤ t ∧ X t w = runningMaximum X t w})
    let g (t : NNReal) (z : NNReal → Real) : Real :=
      max (⨆ u : {u : NNReal // u ∈ D0 ∧ u ≤ t}, z u.1) (z t)
    let W (n : Nat) (z : NNReal → Real) : WithTop NNReal := ⨅ q : ℚ≥0,
      if a ≤ (q : NNReal) ∧ -(1 / ((n : Real)+1)) < z (q : NNReal) - g (q : NNReal) z
      then ((q : NNReal) : WithTop NNReal) else ⊤
    let G : (NNReal → Real) → WithTop NNReal := fun z => ⨆ n, W n z
    Measurable G ∧
      (∀ᵐ w ∂P, G (fun t => X t w) = C w ∧
        (C w ≠ ⊤ → a ≤ (C w).untopD 0 ∧
          X ((C w).untopD 0) w = runningMaximum X ((C w).untopD 0) w)) := by
  classical
  let Y : NNReal → Omega → Real := fun t w => if t = 0 then 0 else X t w
  have hY : IsLevyProcess Y P := Bridges.realLevySourceToPublished P X hX
  obtain ⟨G,hG,hGR,hGF⟩ := Bridges.completedNaturalFiltrationForNormalisation P X hX
  have hRC : IsRightContinuousFiltration (fun t => G t) := by
    intro t
    apply le_antisymm
    · exact le_iInf fun u => G.mono u.2.le
    · have h := hGR.RC t
      rw [Filtration.rightCont_eq] at h
      apply le_trans _ h
      apply le_iInf
      intro j
      apply le_iInf
      intro hj
      exact iInf_le (fun u : {u : NNReal // t < u} => G u.1) ⟨j,hj⟩
  have hGC (t : NNReal) (A : Set Omega) (hA : P A = 0) :
      MeasurableSet[G t] A := by
    obtain ⟨N,hAN,hN,hNP⟩ := exists_measurable_superset_of_null hA
    rw [hG t]
    apply (show MeasurableSpace.generateFrom {S : Set Omega | ∃ N : Set Omega,
      @MeasurableSet Omega (inferInstance : MeasurableSpace Omega) N ∧ P N = 0 ∧ S ⊆ N} ≤ _ from le_sup_right)
    exact MeasurableSpace.measurableSet_generateFrom ⟨N,hN,hNP,hAN⟩
  have hEq : ∀ᵐ w ∂P, ∀ t, X t w = Y t w := by
    filter_upwards [hX.2.1] with w hw
    intro t
    by_cases ht : t = 0 <;> simp [Y,ht,hw]
  have hGA : ∀ t, Measurable[G t] (X t) :=
    (Kyprianou.Ch03.snlCommonVersionFiltrationFieldsV1 P G Y hY hG X hEq hX.1).1
  exact WorkerC1.canonicalDelayedContactFormula P G X hX hG
    ⟨hGF,hRC⟩ hGC hGA a D0 hD0c hD0d hD00
