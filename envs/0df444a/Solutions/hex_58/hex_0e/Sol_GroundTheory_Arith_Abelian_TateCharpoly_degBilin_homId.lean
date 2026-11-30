-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.TateCharpoly.degBilin_homId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:15:20.323654+00:00
-- url     : https://prove2.me/submissions/ef5b732d-ee52-4712-a723-2e02ea7e8294

import Mathlib
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
import Definitions.hex_a6.hex_7b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairingTate
import Definitions.hex_98.hex_0a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateCharpoly
import Theorems.hex_c9.hex_a1.Thm_GroundTheory_Arith_Abelian_TateCharpoly_homDeg_homId
import Theorems.hex_35.hex_e7.Thm_GroundTheory_Arith_Abelian_TateCharpoly_homDeg_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve PadicInt
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F]
open GroundTheory.Arith.Abelian.TateCharpoly
variable {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
namespace GroundTheory.Arith.Abelian.TateCharpoly
theorem _root_.solution (a : isogEnd E) :
    degBilin a homId = 1 + homDeg a - homDeg (homId - a) := by
  have h := degBilin_zsmul_right (-1) a homId
  rw [neg_one_zsmul, smul_eq_mul, neg_one_mul] at h
  have e1 : homDeg (homId - a) = homDeg (a + -homId) := by
    rw [← homDeg_neg, neg_sub, sub_eq_add_neg]
  have e2 : degBilin a (-homId) = homDeg (a + -homId) - homDeg a - homDeg (-homId : isogEnd E) := rfl
  rw [homDeg_neg, homDeg_homId] at e2
  rw [e1, ← neg_neg (degBilin a homId), ← h, e2]
  ring
end GroundTheory.Arith.Abelian.TateCharpoly
