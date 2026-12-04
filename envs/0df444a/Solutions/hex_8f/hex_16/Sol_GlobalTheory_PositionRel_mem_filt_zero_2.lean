-- Prove2me | solution 2 for GlobalTheory.PositionRel.mem_filt_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:29:20.44592+00:00
-- url     : https://prove2.me/submissions/7fd6edd2-0da6-4324-92dd-74daa69f8efa

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_f5.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStepFromSectionKernel
import Theorems.hex_f4.hex_bd.Thm_GlobalTheory_PositionRel_word_zero
import Theorems.hex_d2.hex_4f.Thm_GlobalTheory_PositionRel_word_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.PositionRel
variable {R S : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (N : Submodule ℂ V)
namespace GlobalTheory.PositionRel
theorem _root_.solution (n : N) : (n : V) ∈ filt act N 0 := by
  have := word_mem act N le_rfl (Fin.elim0 : Fin 0 → NC R S) n
  rwa [word_zero, Module.End.one_apply] at this
end GlobalTheory.PositionRel
