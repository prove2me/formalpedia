-- Prove2me | solution 1 for P2M_GroundTheory_Arith_Abelian_eq_zero_of_forall_weilPairing_eq_one__09f9586de385
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:04:18.113586+00:00
-- url     : https://prove2.me/submissions/1b0567c5-d3e2-4c9d-ac6f-1a7c70135ce5

import Mathlib
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Theorems.hex_cd.hex_a3.Thm_GroundTheory_Arith_Abelian_weilPairing_mul_weilPairing_swap
import Theorems.hex_6b.hex_3f.Thm_GroundTheory_Arith_Abelian_eq_zero_of_forall_weilPairing_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine AddSubgroup
universe u
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]
local notation "ι" => algebraMap F W.toAffine.FunctionField
variable {W}
variable (W)
variable {W}
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {n : ℕ} (hn : (n : F) ≠ 0) {S : W.toAffine.Point}
    (hS : n • S = 0) (h : ∀ T : W.toAffine.Point, n • T = 0 → weilPairing W n S T = 1) : S = 0 := by
  refine eq_zero_of_forall_weilPairing_eq_one hn hS fun T hT => ?_
  have := weilPairing_mul_weilPairing_swap hn hS hT
  rwa [h T hT, one_mul] at this
end GroundTheory.Arith.Abelian
