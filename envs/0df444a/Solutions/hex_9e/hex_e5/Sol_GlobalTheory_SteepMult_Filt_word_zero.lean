-- Prove2me | solution 1 for GlobalTheory.SteepMult.Filt.word_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T04:42:56.151414+00:00
-- url     : https://prove2.me/submissions/924a71bc-f6b2-4c63-ba07-9052aa30b60d

import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStableAndIncreasing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
noncomputable section
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.Filt
variable {R S : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (g : Fin 0 → NC R S) : word act g = 1 := by
  simp [word]
