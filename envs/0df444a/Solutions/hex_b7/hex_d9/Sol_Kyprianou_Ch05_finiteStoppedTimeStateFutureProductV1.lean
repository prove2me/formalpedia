-- Prove2me | solution 1 for Kyprianou.Ch05.finiteStoppedTimeStateFutureProductV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:27:58.537695+00:00
-- url     : https://prove2.me/submissions/462d5449-f48d-493f-aa12-e61c5f68101b

import Theorems.hex_31.hex_23.Thm_Kyprianou_Ch05_extendedStoppedMarkFutureProductV1
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Theorems.hex_f3.hex_b6.Thm_Kyprianou_Ch03_completedNaturalStoppedAdaptedEventsV1
import Theorems.hex_4b.hex_01.Thm_Kyprianou_Ch03_finiteStoppingClipV1
import Theorems.hex_42.hex_bb.Thm_Kyprianou_Ch03_completedNaturalClippedStateMeasurableV1
import Theorems.hex_f4.hex_41.Thm_Kyprianou_Ch03_strongMarkovExtendedRestrictedPathV1
import Theorems.hex_19.hex_65.Thm_Kyprianou_Ch03_strongMarkovDeterministicRestrictedPathV1
import Mathlib
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- At an almost-surely finite stopping time of a Levy process on the complete space, the stopping time and stopped state together are independent of the future increment path, which has the original path law. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → ℝ) (hX : IsLevyProcess X P)
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (tau : Omega → WithTop NNReal) (hTau : IsStoppingTime F tau)
    (hfin : ∀ᵐ w ∂P, tau w ≠ ⊤)
    (r : Omega → NNReal) (hr : ∀ w, tau w ≠ ⊤ → tau w = (r w : WithTop NNReal))
    (hR : Measurable r) :
    let I := fun w => (r w,X (r w) w)
    let V := fun w u => X (r w+u) w-X (r w) w
    AEMeasurable I P ∧ AEMeasurable V P ∧
      Measure.map (fun w => (I w,V w)) P =
        (P.map I).prod (P.map (fun w u => X u w)) := by
  dsimp only
  let I : Omega → NNReal × ℝ := fun w => (r w,X (r w) w)
  let V : Omega → (NNReal → ℝ) := fun w u => X (r w+u) w-X (r w) w
  have hRC : ∀ᵐ w ∂P, ∀ s, ContinuousWithinAt (fun u => X u w) (Ici s) s :=
    hX.cadlag_ae.mono (fun w hw s => (hw s).1)
  have hAd := Kyprianou.Ch03.completedNaturalCoordinateAdaptedV1 P X F hNatural
  have hRestr : P.restrict {w | tau w ≠ ⊤} = P := Measure.restrict_eq_self_of_ae_mem hfin
  have hS := Kyprianou.Ch03.completedNaturalStoppedAdaptedEventsV1 P X F hNatural
    X hAd hRC tau hTau r hr univ (by intro s; simpa using hTau s)
  have hState : AEMeasurable (fun w => X (r w) w) P := by
    simpa only [Set.univ_inter,hRestr] using hS.1
  have hI : Measurable I := hR.prodMk hState.nullMeasurable.measurable_of_complete
  have hStopped (C : Set (NNReal × ℝ)) (hC : MeasurableSet C) (s : NNReal) :
      MeasurableSet[F s] (I ⁻¹' C ∩ {w | tau w ≤ (s : WithTop NNReal)}) := by
    obtain ⟨rho,hStop,hBound,hEq⟩ := Kyprianou.Ch03.finiteStoppingClipV1 F tau hTau r hr s
    have hm0 := hStop.measurable_of_le (fun w => WithTop.coe_le_coe.mpr (hBound w))
    have hm : Measurable[F s] rho := by
      have hh := (WithTop.measurable_untopD (0 : NNReal)).comp hm0
      simpa only [Function.comp_def,WithTop.untopD_coe] using hh
    have hZ := Kyprianou.Ch03.completedNaturalClippedStateMeasurableV1 P X F hNatural
      X hAd hRC rho hStop s hBound
    have he : I ⁻¹' C ∩ {w | tau w ≤ (s : WithTop NNReal)} =
        (fun w => (rho w,X (rho w) w)) ⁻¹' C ∩ {w | tau w ≤ (s : WithTop NNReal)} := by
      ext w
      simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_setOf_eq,I]
      constructor
      · intro h
        exact ⟨by rw [hEq w h.2]; exact h.1,h.2⟩
      · intro h
        exact ⟨by simpa only [hEq w h.2] using h.1,h.2⟩
    rw [he]
    exact ((hm.prodMk hZ) hC).inter (hTau s)
  have hV := (Kyprianou.Ch03.strongMarkovExtendedRestrictedPathV1 P F X hX hNatural
    (Kyprianou.Ch03.strongMarkovDeterministicRestrictedPathV1 P F X hX hNatural) tau hTau r hr).1
  have hV' : AEMeasurable V P := by simpa only [hRestr] using hV
  refine ⟨hI.aemeasurable,hV',?_⟩
  have hp := extendedStoppedMarkFutureProductV1 P F X hX hNatural tau hTau r hr
    univ (by intro s; simpa using hTau s) I hI hStopped
  simpa only [Set.univ_inter,hRestr] using hp
