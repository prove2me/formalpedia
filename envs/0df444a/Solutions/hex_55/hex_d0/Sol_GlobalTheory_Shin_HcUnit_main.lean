-- Prove2me | solution 1 for GlobalTheory.Shin.HcUnit.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:22:24.709799+00:00
-- url     : https://prove2.me/submissions/2e632efd-10ac-429f-b556-1d65dc68a9c8

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fe.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLOneLeftRightUnit
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_Shin_HcUnit_brG_zero
import Theorems.hex_c6.hex_55.Thm_GlobalTheory_Shin_HcUnit_tlG_self
import Theorems.hex_e6.hex_1b.Thm_GlobalTheory_Shin_HcUnit_inPar_zero
import Theorems.hex_d1.hex_84.Thm_GlobalTheory_Shin_HcUnit_inPar_self
import Theorems.hex_e0.hex_51.Thm_GlobalTheory_Shin_HcUnit_gal_id
import Theorems.hex_03.hex_81.Thm_GlobalTheory_Shin_HcUnit_mean_class
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace GlobalTheory.Shin.HcUnit
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]
private theorem card_infinitePlace_eq_f {G : Type} {p : G → Prop} (h : ∀ x, p x) :
    Nat.card {x // p x} = Nat.card G :=
  Nat.card_congr (Equiv.subtypeUnivEquiv h)
end GlobalTheory.Shin.HcUnit
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcUnit
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]
namespace GlobalTheory.Shin.HcUnit
theorem _root_.solution : ∀ (F : Type) [Field F] [Finite F], ∀ (a : ℕ) (α : GL (Fin a) F → ℂ), IsCl α →
    hc 0 a (fun _ => 1) α a = α ∧ hc a 0 α (fun _ => 1) a = α := by
  intro F _ _ a α hα
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩
  · simp only [hc, hcTw]
    rw [card_infinitePlace_eq_f inPar_zero]
    simp only [gal_id, inPar_zero, ↓reduceIte, brG_zero, one_mul]
    exact mean_class hα x
  · simp only [hc, hcTw]
    rw [card_infinitePlace_eq_f inPar_self]
    simp only [gal_id, inPar_self, ↓reduceIte, tlG_self, mul_one]
    exact mean_class hα x
end GlobalTheory.Shin.HcUnit
