-- Prove2me | solution 1 for GlobalTheory.BadShare.CoDiag.conj_diagUnit_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:37:14.706909+00:00
-- url     : https://prove2.me/submissions/391706ce-c255-4ab0-9226-915aa908b7a5

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_8c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShape

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.CoDiag
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.BadShare.CoDiag
theorem _root_.solution (t : Fin N → (ZMod g)ˣ) (u : GG g N) (a b : Fin N) :
    (diagUnit t * u * (diagUnit t)⁻¹).val a b = (t a : ZMod g) * u.val a b * ((t b)⁻¹ : (ZMod g)ˣ) := by
  have : (diagUnit t * u * (diagUnit t)⁻¹).val
      = Matrix.diagonal (fun a => (t a : ZMod g)) * u.val * Matrix.diagonal (fun a => (((t a)⁻¹ : (ZMod g)ˣ) : ZMod g)) := rfl
  rw [this, Matrix.mul_diagonal, Matrix.diagonal_mul]
end GlobalTheory.BadShare.CoDiag
