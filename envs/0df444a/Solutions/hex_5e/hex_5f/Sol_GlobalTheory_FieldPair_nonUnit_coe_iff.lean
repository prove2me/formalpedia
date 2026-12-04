-- Prove2me | solution 1 for GlobalTheory.FieldPair.nonUnit_coe_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:54:27.82306+00:00
-- url     : https://prove2.me/submissions/da39ed8e-08f2-43a2-a31a-cf0c5a22f228

import Mathlib
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_03.hex_74.Thm_GlobalTheory_FieldPair_Place_IsFormOrd_ne_zero
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_FieldPair_Place_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]
namespace GlobalTheory.FieldPair
theorem _root_.solution {R : Subring K} (x : R) : NonUnit R (x : K) ↔ ¬ IsUnit x := by
  constructor
  · rintro ⟨_, h | h⟩ hu
    · exact hu.ne_zero (Subtype.ext h)
    · obtain ⟨y, hy⟩ := hu.exists_right_inv
      have e : (x : K) * y = 1 := congrArg Subtype.val hy
      exact h ((eq_inv_of_mul_eq_one_right e) ▸ y.2)
  · intro h
    refine ⟨x.2, ?_⟩
    by_contra hc
    push Not at hc
    exact h (IsUnit.of_mul_eq_one ⟨_, hc.2⟩ (Subtype.ext (mul_inv_cancel₀ hc.1)))
end GlobalTheory.FieldPair
