-- Prove2me | solution 1 for Kyprianou.Ch10.Round27.repair_10_14_right_continuity
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T18:33:25.362504+00:00
-- url     : https://prove2.me/submissions/b3f444e7-8e85-43b9-899a-8600185b1c68

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_d0.hex_c1.Thm_Kyprianou_Ch10_LampertiRepair_actual_conditioned_lamperti_complete

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

open MeasureTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning levyDensity levyNaturalPast)
open scoped ENNReal NNReal Topology
-- CARD-PREAMBLE-END

theorem solution :
    ∀ (Ω D : Type) (mΩ : MeasurableSpace Ω) (mD : MeasurableSpace D),
      letI : MeasurableSpace Ω := mΩ
      letI : MeasurableSpace D := mD
      ∀ (X : Levy.PositiveJumpPaths Ω) (Y : CSBPRaw D) (T : Mechanism.Parameters)
      (hX : Levy.HasLevyLaw X)
      (hK : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
      (hk : T.killing = 0)
      (hB : HasBranching Y) (hM : HasPathMarkov Y) (hID : HasIdentifiedMechanism Y T)
      (x : Time) (hx : 0 < x)
      (CX : Conditioning.CandidateLaw Ω) (CY : Conditioning.CandidateLaw D)
      (hCX : IsLevyConditioning X x CX) (hCY : IsPopulationConditioning Y 0 x CY)
      (hQX : Conditioning.HasConditionedProbability CX)
      (hQY : Conditioning.HasConditionedProbability CY)
      (hYC : ∀ᵐ w ∂CY.tilted, ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t),
      (CX.tilted.map (fun w : Ω => fun t : Time =>
        ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w) (t : Mass)).toNNReal w)) =
         CY.tilted.map (fun w : D => fun t : Time => Y.process t w)) ∧
      (CY.tilted.map (fun w : D => fun t : Time => encodeKilled (lampertiReverse Y w t)) =
        CX.tilted.map (fun w : Ω => fun t : Time =>
          encodeKilled (Killing.atLifetime X.path (Levy.firstStrictNegative X.path) t w))) := by
  intro Ω D mΩ mD X Y T hX hK hk hB hM hID x hx CX CY hCX hCY hQX hQY hYC
  exact Kyprianou.Ch10.LampertiRepair.actual_conditioned_lamperti_complete X Y T hX hK hk hB hM hID x hx CX CY hCX hCY hQX hQY hYC
