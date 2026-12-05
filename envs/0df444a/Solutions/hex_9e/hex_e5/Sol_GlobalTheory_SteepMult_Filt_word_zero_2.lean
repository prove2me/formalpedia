-- Prove2me | solution 2 for GlobalTheory.SteepMult.Filt.word_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T11:46:27.066008+00:00
-- url     : https://prove2.me/submissions/9dae5d7b-0e9a-465f-b1d5-ce5ff31a6c2f

import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStableAndIncreasing
import Theorems.hex_f4.hex_bd.Thm_GlobalTheory_PositionRel_word_zero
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
theorem _root_.solution (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (g : Fin 0 → NC R S) : word act g = 1 := by
  first
  | exact (GlobalTheory.PositionRel.word_zero g)
  | (intros; exact (GlobalTheory.PositionRel.word_zero g))
  | (apply GlobalTheory.PositionRel.word_zero <;> first | assumption | infer_instance)
