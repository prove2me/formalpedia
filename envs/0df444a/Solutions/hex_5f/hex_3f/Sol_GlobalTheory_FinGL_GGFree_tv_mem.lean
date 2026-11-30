-- Prove2me | solution 1 for GlobalTheory.FinGL.GGFree.tv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:50:01.020119+00:00
-- url     : https://prove2.me/submissions/0e428fad-5ddb-4da1-9563-d29c4aa890ed

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOne
import Theorems.hex_71.hex_90.Thm_GlobalTheory_FinGL_GGFree_tv_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.GGFree
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}
namespace GlobalTheory.FinGL.GGFree
theorem _root_.solution (i j : Fin r) (h : i < j) (x : F) : tv i j h.ne x ∈ unip F r := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · have hab' : b < a := hab
    rw [tv_val, Matrix.add_apply, Matrix.one_apply_ne hab'.ne', Matrix.single_apply_of_ne, add_zero]
    rintro ⟨rfl, rfl⟩
    exact lt_asymm h hab'
  · rw [tv_val, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply_of_ne, add_zero]
    rintro ⟨rfl, rfl⟩
    exact lt_irrefl _ h
end GlobalTheory.FinGL.GGFree
