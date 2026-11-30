-- Prove2me | solution 1 for GlobalTheory.PsChar.map_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:19:38.684817+00:00
-- url     : https://prove2.me/submissions/c954c0ad-76ee-434b-a620-8b22b6543012

import Mathlib
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsChar
variable {M A : Type*} [Monoid M] [CommRing A]
namespace GlobalTheory.PsChar
theorem _root_.solution {B : Type*} [CommRing B] (f : A →+* B) (T : M → A) :
    ∀ (n : ℕ) (x : Fin n → M), f (alt T n x) = alt (fun g => f (T g)) n x
  | 0, _ => by simp [alt]
  | n + 1, x => by simp [alt, solution f T n]
end GlobalTheory.PsChar
