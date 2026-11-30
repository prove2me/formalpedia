-- Prove2me | solution 1 for GlobalTheory.Shin.hc_isCl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:22:13.912666+00:00
-- url     : https://prove2.me/submissions/5da51735-1c28-4df2-9212-5119cb88a1ce

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvariantSubspaceMobiusInverseCharpolyLinearEqui
import Definitions.hex_51.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFun
import Theorems.hex_10.hex_40.Thm_GlobalTheory_Shin_gal_id_eq
import Theorems.hex_c4.hex_40.Thm_GlobalTheory_Shin_hcTw_twisted_class

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin
namespace GlobalTheory.Shin
theorem _root_.solution {F : Type} [Field F] (a b n : ℕ) (α : GL (Fin a) F → ℂ) (β : GL (Fin b) F → ℂ) :
    IsCl (hc a b α β n) := by
  intro x y
  have := hcTw_twisted_class (RingHom.id F) a b n α β x y
  rw [gal_id_eq] at this
  exact this
end GlobalTheory.Shin
