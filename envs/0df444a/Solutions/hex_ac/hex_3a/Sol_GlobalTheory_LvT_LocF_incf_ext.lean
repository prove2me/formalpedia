-- Prove2me | solution 1 for GlobalTheory.LvT.LocF.incf_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:01:49.202256+00:00
-- url     : https://prove2.me/submissions/b6d6063a-17f1-4c79-bdc0-1ff6fe3ba4d4

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open GlobalTheory.LvT.LocF
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
namespace GlobalTheory.LvT.LocF
theorem _root_.solution (p p' : PP Lc n) (hL : ∀ x, x ∈ p.1.L ↔ x ∈ p'.1.L) (hf : ∀ x ∈ p.1.L, p.1.f x = p'.1.f x) :
    p = p' := by
  apply Subtype.ext
  apply Raw.ext
  · exact Submodule.ext hL
  · funext x
    by_cases hx : x ∈ p.1.L
    · exact hf x hx
    · rw [p.2.off x hx, p'.2.off x (fun h => hx ((hL x).2 h))]
end GlobalTheory.LvT.LocF
