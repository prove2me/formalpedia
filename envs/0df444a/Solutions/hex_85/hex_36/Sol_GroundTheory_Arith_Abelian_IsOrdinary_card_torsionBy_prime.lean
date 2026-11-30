-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.IsOrdinary.card_torsionBy_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:40:45.448305+00:00
-- url     : https://prove2.me/submissions/ff0e8bef-88d8-4a2a-92f3-cebe2d9732f1

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Theorems.hex_27.hex_22.Thm_GroundTheory_Arith_Abelian_card_torsionBy_prime_eq_one_or_eq
import Theorems.hex_5d.hex_8d.Thm_GroundTheory_Arith_Abelian_isSupersingular_iff_card_torsionBy_eq_one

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
namespace GroundTheory.Arith.Abelian
namespace IsOrdinary
theorem _root_.solution (h : IsOrdinary E p) :
    Nat.card (AddSubgroup.torsionBy E.toAffine.Point (p : ℤ)) = p :=
  (card_torsionBy_prime_eq_one_or_eq E p).resolve_left
    (fun h1 => h ((isSupersingular_iff_card_torsionBy_eq_one E p).mpr h1))
end IsOrdinary
end GroundTheory.Arith.Abelian
