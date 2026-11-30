-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.card_torsionBy_prime_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:04:03.902233+00:00
-- url     : https://prove2.me/submissions/2380fbb7-510e-44be-83e2-6f427d4898b2

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Theorems.hex_c2.hex_dd.Thm_GroundTheory_Arith_Abelian_card_torsion_lt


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
omit [IsAlgClosed F]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution :
    Nat.card (AddSubgroup.torsionBy E.toAffine.Point (p : ℤ)) < p ^ 2 := by
  have h := card_torsion_lt E p
  rwa [← Nat.card_congr (Equiv.subtypeEquivRight fun P => Submodule.mem_torsionBy_iff _ _)] at h
end GroundTheory.Arith.Abelian
