-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxf.dT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:44:05.173882+00:00
-- url     : https://prove2.me/submissions/ee99eaab-a00f-44eb-aa44-6c37d95b1df3

import Definitions.hex_ce.hex_57.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_EigLocal
import Theorems.hex_d6.hex_f3.Thm_PositivityTheory_RgBcC_Cxf_dEntry
import Theorems.hex_98.hex_b8.Thm_PositivityTheory_RgBcC_Cxf_dMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
namespace PositivityTheory.RgBcC.Cxf
end PositivityTheory.RgBcC.Cxf
set_option autoImplicit false
noncomputable section
open Matrix
open scoped Kronecker
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxf
open PositivityTheory.RgTw (Mat)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι]
namespace PositivityTheory.RgBcC.Cxf
theorem _root_.solution {F : E → Matrix κ μ ℂ} (hF : DifferentiableAt ℝ F x) : DifferentiableAt ℝ (fun y => (F y)ᵀ) x := dMat fun i j => dEntry hF j i
end PositivityTheory.RgBcC.Cxf
