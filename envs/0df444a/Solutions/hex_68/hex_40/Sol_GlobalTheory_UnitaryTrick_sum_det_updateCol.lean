-- Prove2me | solution 1 for GlobalTheory.UnitaryTrick.sum_det_updateCol
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:29:19.047232+00:00
-- url     : https://prove2.me/submissions/38c8156f-6e64-4e67-ba51-4752e38fc4ca

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightModuleUnitaryForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
open Matrix
open scoped Kronecker
open GlobalTheory GlobalTheory.UnitaryTrick
variable {R S : ℕ}
variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
theorem solution (M A : Matrix K K ℂ) :
    ∑ i, det (M.updateCol i fun l => (A * M) l i) = trace A * det M := by
  have : ∀ i, det (M.updateCol i fun l => (A * M) l i) = (adjugate M * (A * M)) i i := by
    intro i
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  simp only [this]
  change trace (adjugate M * (A * M)) = _
  rw [← mul_assoc, trace_mul_comm, ← mul_assoc, mul_adjugate]
  simp [mul_comm]
