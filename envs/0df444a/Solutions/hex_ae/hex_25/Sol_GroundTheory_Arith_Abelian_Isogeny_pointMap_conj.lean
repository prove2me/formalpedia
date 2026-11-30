-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.pointMap_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:13:52.972971+00:00
-- url     : https://prove2.me/submissions/7bb4ae54-38f0-4da6-b400-8d4eb7c55508

import Mathlib
import Definitions.hex_90.hex_6d.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDescent
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
import Definitions.hex_86.hex_8e.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
import Theorems.hex_26.hex_7c.Thm_GroundTheory_Global_galPt_val
import Theorems.hex_56.hex_0e.Thm_GroundTheory_Global_galPt_constMap
import Theorems.hex_55.hex_93.Thm_GroundTheory_Global_galPt_map_translate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω]
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
namespace GroundTheory.Global
namespace _root_.GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution [IsAlgClosed Ω] [DecidableEq Ω]
    (g : Ω ≃ₐ[F] Ω) (ψ : Isogeny (E.baseChange Ω) (E'.baseChange Ω))
    (R : (E.baseChange Ω).toAffine.Point) :
    (ψ.conj g).pointMap (galPointsHom F Ω E g R) = galPointsHom F Ω E' g (ψ.pointMap R) := by
  apply Isogeny.pointMap_eq_of_map_translate
  have h := congrArg (galPt E E' g) (ψ.map_translate R)
  rw [galPt_map_translate, map_add, galPt_val, galPt_constMap] at h
  exact h
end _root_.GroundTheory.Arith.Abelian.Isogeny
end GroundTheory.Global
