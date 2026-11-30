-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.map_noiseLeaves_eq_leafPairLaw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:11:15.437158+00:00
-- url     : https://prove2.me/submissions/0f1f8cf5-fbb0-4a45-a104-5793817cdee2

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Theorems.hex_6c.hex_28.Thm_FD1D_V5_ContinuousProcess_map_noiseLeaves

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (s : SpatialState m) :
    Measure.map
        (fun z : Noise =>
          ((Dynamics.stateDyadicMass a (spatialCount L s)).selectedIndex
              (z.1 : ℝ),
            DyadicMass.uniformArrivalLeaf L (z.2 : ℝ)))
        noiseLaw =
      (leafPairLaw (L := L) a ha hm s).toMeasure := by
  exact map_noiseLeaves
    (Dynamics.stateDyadicMass a (spatialCount L s))
    (Dynamics.stateDyadicMass_isProbability
      a ha hm (spatialCount L s))
end FD1D.V5.ContinuousProcess
