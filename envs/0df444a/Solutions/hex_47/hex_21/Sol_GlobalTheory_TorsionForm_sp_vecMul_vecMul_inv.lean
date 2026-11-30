-- Prove2me | solution 1 for GlobalTheory.TorsionForm.sp_vecMul_vecMul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:28:20.09062+00:00
-- url     : https://prove2.me/submissions/02b6b6df-4976-44b5-b311-3501e862a02a

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_b5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSymplecticPreimage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm
namespace GlobalTheory.TorsionForm
theorem _root_.solution {g : ℕ} (γ : Sp g) (x : Fl g) :
    (x ᵥ* γ.mat) ᵥ* (γ⁻¹).mat = x := by
  have h : γ.mat * (γ⁻¹).mat = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  rw [Matrix.vecMul_vecMul, h, Matrix.vecMul_one]
end GlobalTheory.TorsionForm
