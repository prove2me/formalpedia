-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.degree_eq_insepDeg_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:28:56.445738+00:00
-- url     : https://prove2.me/submissions/f334402f-3858-470f-892a-5616c18d9ff0

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_6e.hex_cb.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenySeparable
import Theorems.hex_c2.hex_5b.Thm_GroundTheory_Arith_Abelian_Isogeny_finrank_fixedKer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
namespace GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (φ : Isogeny E E') :
    φ.degree = φ.insepDeg * Nat.card φ.pointHom.ker := by
  haveI : Module.Free φ.comap.fieldRange φ.fixedKer := Module.Free.of_divisionRing _ _
  haveI : Module.Free φ.fixedKer E.toAffine.FunctionField := Module.Free.of_divisionRing _ _
  rw [degree, insepDeg, ← finrank_fixedKer, Module.finrank_mul_finrank]
end GroundTheory.Arith.Abelian.Isogeny
