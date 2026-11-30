-- Prove2me | solution 1 for GlobalTheory.MaxEvenLat.hform_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:30:25.780212+00:00
-- url     : https://prove2.me/submissions/6f489b66-8c70-40ac-b8b5-b2e74e6545d6

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeAdelic
import Theorems.hex_f3.hex_35.Thm_GlobalTheory_MaxEvenLat_hform_add_left
import Theorems.hex_b8.hex_00.Thm_GlobalTheory_MaxEvenLat_hform_add_right
import Theorems.hex_c6.hex_2e.Thm_GlobalTheory_MaxEvenLat_hform_smul_left
import Theorems.hex_14.hex_60.Thm_GlobalTheory_MaxEvenLat_hform_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.MaxEvenLat
open Formalism.UG
variable {A : Type} [CommRing A] {n : ℕ}
namespace GlobalTheory.MaxEvenLat
theorem _root_.solution (σ : A →+* A) (J : Matrix (Fin n) (Fin n) A) (l l' x : Fin n → A) (c c' : A) :
    hform σ J (l + c • x) (l' + c' • x) = hform σ J l l' + c' * hform σ J l x
      + σ c * hform σ J x l' + σ c * (c' * hform σ J x x) := by
  rw [hform_add_left, hform_add_right, hform_add_right, hform_smul_left, hform_smul_left,
    hform_smul_right, hform_smul_right]
  ring
end GlobalTheory.MaxEvenLat
