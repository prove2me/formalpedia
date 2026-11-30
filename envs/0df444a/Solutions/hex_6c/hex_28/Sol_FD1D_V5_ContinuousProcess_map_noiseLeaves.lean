-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.map_noiseLeaves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:03:11.598447+00:00
-- url     : https://prove2.me/submissions/9877d3dc-0951-4646-bd6f-52846dee157c

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Theorems.hex_28.hex_0d.Thm_FD1D_V5_ContinuousProcess_map_selectedIndex_volume
import Theorems.hex_bd.hex_2b.Thm_FD1D_V5_ContinuousProcess_map_uniformArrivalLeaf_volume
import Theorems.hex_4b.hex_6e.Thm_FD1D_FiniteLaw_toMeasure_product
attribute [local simp] FD1D.FiniteLaw.toMeasure_product



set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (q : DyadicMass L) (hq : q.IsProbability) :
    Measure.map
        (fun z : Noise =>
          (q.selectedIndex (z.1 : ℝ),
            DyadicMass.uniformArrivalLeaf L (z.2 : ℝ)))
        noiseLaw =
      ((q.selectedIndexLaw hq).product
        (FiniteLaw.uniform : FiniteLaw (DyadicNode L))).toMeasure := by
  rw [FiniteLaw.toMeasure_product, noiseLaw]
  rw [← map_selectedIndex_volume q hq,
    ← map_uniformArrivalLeaf_volume L]
  exact (Measure.map_prod_map volume volume
    (q.selectedIndex_measurable.comp measurable_subtype_coe)
    ((DyadicMass.uniformArrivalMass L).selectedIndex_measurable.comp
      measurable_subtype_coe)).symm
end FD1D.V5.ContinuousProcess
