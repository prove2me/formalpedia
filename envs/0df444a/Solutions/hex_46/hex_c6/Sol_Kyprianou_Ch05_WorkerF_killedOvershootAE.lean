-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.killedOvershootAE
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:30:44.623298+00:00
-- url     : https://prove2.me/submissions/37a4743c-924e-4b07-bb63-131a8e478ee8

import Mathlib
import Theorems.hex_6f.hex_a8.Thm_Kyprianou_Ch05_WorkerF_killedClockAE
import Theorems.hex_49.hex_bf.Thm_Kyprianou_Ch04_levyJointMeasurableVersionV1
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false


theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal) (eta x : ℝ)
    (hKilled : IsKilledSubordinator P Y death eta) (hx : 0 ≤ x) :
    NullMeasurableSet {w | PassageFinite Y death x w} P ∧
      AEMeasurable (passageOvershoot Y death x) P := by
  have hk := Kyprianou.Ch05.WorkerF.killedClockAE P Y death eta x hKilled hx
  refine ⟨?_, ?_⟩
  · exact hk.nullMeasurableSet_preimage (measurableSet_singleton (⊤ : ENNReal)).compl
  · have ht : AEMeasurable (passageFiniteTime Y death x) P :=
      ENNReal.measurable_toNNReal.comp_aemeasurable hk
    obtain ⟨Z,hZm,hZ⟩ := Kyprianou.Ch04.levyJointMeasurableVersionV1 P Y hKilled.1.1
    have hM : AEMeasurable (fun w => Z (passageFiniteTime Y death x w) w - x) P :=
      (hZm.comp_aemeasurable (ht.prodMk aemeasurable_id)).sub_const x
    apply hM.congr
    filter_upwards [hZ] with w hw
    simp only [passageOvershoot, hw]
