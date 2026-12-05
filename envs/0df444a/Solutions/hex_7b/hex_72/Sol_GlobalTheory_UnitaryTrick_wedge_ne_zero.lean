-- Prove2me | solution 1 for GlobalTheory.UnitaryTrick.wedge_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:04:58.088203+00:00
-- url     : https://prove2.me/submissions/34ba02d5-285d-4474-8584-10de08489d65

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightModuleUnitaryForm
import Theorems.hex_cc.hex_ef.Thm_GlobalTheory_UnitaryTrick_wedge_apply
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
theorem solution (ι : K → I) (hι : Function.Injective ι) : wedge ι ≠ 0 := by
  intro h
  have := wedge_apply ι ι
  have e : (of fun l j => (1 : Matrix I I ℂ) (ι j) (ι l)) = 1 := by
    ext l j
    simp [one_apply, hι.eq_iff, eq_comm]
  rw [h, e] at this
  simp at this
