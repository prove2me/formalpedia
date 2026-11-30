-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParamInt.intSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:37:12.01636+00:00
-- url     : https://prove2.me/submissions/7b8461e3-bd1a-4967-919e-72f6e60ffc96

import Mathlib
import Definitions.hex_34.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_IntSmooth
import Definitions.hex_ab.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnOfIteratedFDerivZero
import Theorems.hex_8e.hex_55.Thm_GlobalTheory_CompanionTheory_ParamInt_contDiffOn_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParamInt
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] {ν : Measure X} [IsFiniteMeasureOnCompacts ν]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
namespace GlobalTheory.CompanionTheory.ParamInt
theorem _root_.solution : PositivityTheory.RgBcC.VC.IntSmooth := by
  intro n X _ _ _ _ ν _ V _ _ _ F h1 h2 h3
  haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
  have hU : IsOpen (PositivityTheory.RgBcC.GLs n) := by
    have h : Continuous fun g : PositivityTheory.RgTw.Mat n => g.det := Continuous.matrix_det continuous_id
    exact isOpen_ne_fun h continuous_const
  exact contDiffOn_integral hU F h1 h2 h3
end GlobalTheory.CompanionTheory.ParamInt
