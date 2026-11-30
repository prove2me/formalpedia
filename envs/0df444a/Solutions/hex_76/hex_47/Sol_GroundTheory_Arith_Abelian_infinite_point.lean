-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.infinite_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:07:16.599365+00:00
-- url     : https://prove2.me/submissions/cba205e3-3dc3-49e4-bebb-43010210dedf

import Mathlib
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
import Theorems.hex_3a.hex_49.Thm_GroundTheory_Arith_Abelian_infinite_of_isSepClosed
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some



set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (E : WeierstrassCurve F) [E.IsElliptic] : Infinite E.toAffine.Point := by
  have : Infinite F := infinite_of_isSepClosed F
  choose y hy using fun x : F => exists_equation E x
  refine Infinite.of_injective (fun x : F => Point.some x (y x)
    (equation_iff_nonsingular.mp (hy x))) fun a b hab => ?_
  simp only [Point.some.injEq] at hab
  exact hab.1
end GroundTheory.Arith.Abelian
