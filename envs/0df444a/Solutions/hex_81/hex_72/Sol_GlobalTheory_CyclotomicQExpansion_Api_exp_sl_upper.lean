-- Prove2me | solution 1 for GlobalTheory.CyclotomicQExpansion.Api.exp_sl_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:39:07.208878+00:00
-- url     : https://prove2.me/submissions/0cbe3a25-5740-4a99-ba76-c7f69a6a4a2b

import Mathlib
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Letter
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Theorems.hex_71.hex_6f.Thm_GlobalTheory_CyclotomicQExpansion_Api_ent_div_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.CyclotomicQExpansion
open GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
open GlobalTheory.CyclotomicQExpansion.Api
attribute [local simp] coeff_cm coeff_qD
namespace GlobalTheory.CyclotomicQExpansion.Api
theorem _root_.solution (X : Tower Ω ε) (g : GQ) (hg : ent g 1 0 = 0) (f : X.K) :
    X.exp (X.sl g f) = sub ε (ent g 0 0) (ent g 0 1) (ent g 1 1) (X.exp f) := by
  have h := ent_div_pos g hg
  ext s
  obtain ⟨r, rfl⟩ : ∃ r, s = r * ent g 0 0 / ent g 1 1 :=
    ⟨s / (ent g 0 0 / ent g 1 1), by rw [mul_div_assoc, div_mul_cancel₀ _ h.ne']⟩
  rw [X.exp_upper g hg, coeff_sub_upper h]
end GlobalTheory.CyclotomicQExpansion.Api
