-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.card_ker_mulIsogeny_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:05:35.10531+00:00
-- url     : https://prove2.me/submissions/c70ee73d-9522-4709-a194-5cddbff59d1b

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Theorems.hex_49.hex_99.Thm_GroundTheory_Arith_Abelian_Isogeny_pointMap_mulIsogeny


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
omit hp [CharP F p]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (hn : (p : ℤ) ≠ 0) :
    Nat.card (mulIsogeny E p hn).pointHom.ker =
      Nat.card (AddSubgroup.torsionBy E.toAffine.Point (p : ℤ)) := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun P => ?_)
  rw [AddMonoidHom.mem_ker, Isogeny.pointHom_apply, Isogeny.pointMap_mulIsogeny,
    mem_torsionBy_natCast_iff, natCast_zsmul]
end GroundTheory.Arith.Abelian
