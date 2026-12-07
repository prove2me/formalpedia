-- Prove2me | solution 2 for GlobalTheory.SteepMult.TLie.factorOp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:08:12.154753+00:00
-- url     : https://prove2.me/submissions/d76bd1a0-309f-4d6c-a7f1-5b20a28c768b

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionIsLieAction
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
theorem solution (k : ℕ) (i : Fin k) (Z : Mat R S) (Ψ : (Fin k → NC R S) → W) (g : Fin k → NC R S) :
    factorOp k i Z Ψ g = ∑ x, adP Z (g i) x • Ψ (Function.update g i x) := by 
  rfl
