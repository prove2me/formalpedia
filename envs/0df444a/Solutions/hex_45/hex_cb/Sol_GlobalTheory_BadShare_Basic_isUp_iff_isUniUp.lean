-- Prove2me | solution 1 for GlobalTheory.BadShare.Basic.isUp_iff_isUniUp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:43:28.450069+00:00
-- url     : https://prove2.me/submissions/ee33ec61-1c85-4527-a551-fe2f2a26efca

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_fc.hex_1c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CharIdem
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_36.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharIdemOfIsSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.Basic
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
open Formalism.MainNotions.ArithmeticCylinders
namespace GlobalTheory.BadShare.Basic
theorem _root_.solution (u : GG g N) : IsUp g N u ↔ IsUniUp u.val := by
  unfold IsUp IsUniUp
  constructor
  · rintro ⟨h1, h2⟩ a b
    refine ⟨h2 a b, fun hab => ?_⟩
    subst hab
    exact h1 a
  · intro h
    exact ⟨fun a => (h a a).2 rfl, fun a b hab => (h a b).1 hab⟩
end GlobalTheory.BadShare.Basic
