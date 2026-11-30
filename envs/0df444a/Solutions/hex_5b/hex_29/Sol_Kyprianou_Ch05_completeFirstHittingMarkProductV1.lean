-- Prove2me | solution 1 for Kyprianou.Ch05.completeFirstHittingMarkProductV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:47:23.525403+00:00
-- url     : https://prove2.me/submissions/82a8afb0-93fa-453e-b60e-8cc98bfc29cc

import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_63.hex_31.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime_of_isOpen
import Theorems.hex_b7.hex_d9.Thm_Kyprianou_Ch05_finiteStoppedTimeStateFutureProductV1
import Mathlib
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- The Chapter 3 completed natural filtration and open hitting stopping-time theorem permit the stopped-time/state and future-path product law at a finite first passage. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (Y : NNReal → Omega → ℝ) (hY : IsLevyProcess Y P)
    (x : ℝ) (hfin : ∀ᵐ w ∂P, Kyprianou.Ch03.firstHittingTime Y (Ioi x) w ≠ ⊤) :
    let tau := Kyprianou.Ch03.firstHittingTime Y (Ioi x)
    let r := fun w => (tau w).untopD 0
    let I := fun w => (r w,Y (r w) w)
    let V := fun w u => Y (r w+u) w-Y (r w) w
    P.map (fun w => (I w,V w)) = (P.map I).prod (P.map (fun w u => Y u w)) := by
  dsimp only
  let tau := Kyprianou.Ch03.firstHittingTime Y (Ioi x)
  let r : Omega → NNReal := fun w => (tau w).untopD 0
  let e : Omega → NNReal := fun w => (Kyprianou.Ch03.firstEntranceTime Y (Ioi x) w).untopD 0
  have hr (w : Omega) (hw : tau w ≠ ⊤) : tau w = (r w : WithTop NNReal) := by
    unfold r
    cases h : tau w using WithTop.recTopCoe with
    | top => exact False.elim (hw h)
    | coe t => rw [WithTop.untopD_coe]
  have he (w : Omega) (hw : Kyprianou.Ch03.firstEntranceTime Y (Ioi x) w ≠ ⊤) :
      Kyprianou.Ch03.firstEntranceTime Y (Ioi x) w = (e w : WithTop NNReal) := by
    unfold e
    cases h : Kyprianou.Ch03.firstEntranceTime Y (Ioi x) w using WithTop.recTopCoe with
    | top => exact False.elim (hw h)
    | coe t => rw [WithTop.untopD_coe]
  have hcoord (t : NNReal) : Measurable (Y t) :=
    (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hY t).nullMeasurable.measurable_of_complete
  obtain ⟨F,hF⟩ := Kyprianou.Ch03.completedNaturalFiltrationExistsV1 P Y hcoord
  have hStop : IsStoppingTime F tau :=
    Kyprianou.Ch03.entranceHit_firstHittingIsStoppingTime_of_isOpen
      P F Y hY hF (Ioi x) isOpen_Ioi e r
      (fun w hw => he w (by simpa using hw)) (fun w hw => hr w (by simpa using hw))
  have hTau : Measurable tau := hStop.measurable.mono hStop.measurableSpace_le le_rfl
  have hR : Measurable r := (WithTop.measurable_untopD 0).comp hTau
  exact (finiteStoppedTimeStateFutureProductV1 P Y hY F hF tau hStop hfin r hr hR).2.2
