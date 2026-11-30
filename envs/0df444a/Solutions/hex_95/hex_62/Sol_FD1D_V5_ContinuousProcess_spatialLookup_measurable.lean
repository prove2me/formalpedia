-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.spatialLookup_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:08:38.997667+00:00
-- url     : https://prove2.me/submissions/bba6a769-5d81-457a-8934-3d23b534802b

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution :
    Measurable (fun p : SpatialState m × Fin m => p.1 p.2) := by
  have hswap :
      Measurable (fun p : Fin m × SpatialState m => p.2 p.1) := by
    apply measurable_from_prod_countable_right
    intro j
    exact measurable_pi_apply j
  exact hswap.comp measurable_swap
end FD1D.V5.ContinuousProcess
