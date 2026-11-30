-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.isSupersingular_iff_card_ker_mulIsogeny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:40:48.811591+00:00
-- url     : https://prove2.me/submissions/d49aeb1b-833a-4a0a-9808-55964b347a57

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Theorems.hex_5d.hex_8d.Thm_GroundTheory_Arith_Abelian_isSupersingular_iff_card_torsionBy_eq_one
import Theorems.hex_bc.hex_d0.Thm_GroundTheory_Arith_Abelian_card_ker_mulIsogeny_natCast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] (E : WeierstrassCurve F)
  [E.IsElliptic] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
omit [CharP F p]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (hn : (p : ℤ) ≠ 0) :
    IsSupersingular E p ↔ Nat.card (mulIsogeny E p hn).pointHom.ker = 1 := by
  rw [card_ker_mulIsogeny_natCast, isSupersingular_iff_card_torsionBy_eq_one]
end GroundTheory.Arith.Abelian
