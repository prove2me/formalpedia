-- Prove2me | solution 2 for PositivityTheory.RgBcC.Cxe.mem_GLs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-28T20:43:05.635144+00:00
-- url     : https://prove2.me/submissions/387a2d95-802b-48d1-b583-e18775dd6501

import Definitions.hex_72.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_ContDiffOnMatrixIff
import Definitions.hex_1c.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_ContDiffConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff Kronecker
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxe
open PositivityTheory.RgTw (Mat hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {n : ℕ}

set_option maxHeartbeats 400000 in
theorem solution {x : Mat n} : x ∈ GLs n ↔ IsUnit x.det := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [GLs, Mat]; done)
  | (simp [GLs, Mat] <;> ring)
  | (unfold GLs Mat <;> simp)
  | (simp only [GLs, Mat] <;> rfl)
