-- Prove2me | solution 1 for GlobalTheory.SteepMult.TLie.ptOp_comm_factorOp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:51:16.524058+00:00
-- url     : https://prove2.me/submissions/6ccd0c65-00bb-4990-a6f8-41d4b628087c

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionIsLieAction
import Theorems.hex_b9.hex_0c.Thm_GlobalTheory_SteepMult_TLie_factorOp_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.TLie
variable {R S : ℕ}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
theorem solution (k : ℕ) (i : Fin k) (A : Module.End ℂ W) (Z : Mat R S) :
    (ptOp k A * factorOp k i Z : Module.End ℂ ((Fin k → NC R S) → W)) = factorOp k i Z * ptOp k A := by
  refine LinearMap.ext fun Ψ => funext fun g => ?_
  simp [ptOp, factorOp_apply]
