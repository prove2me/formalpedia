-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.map_ofMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:44:44.095814+00:00
-- url     : https://prove2.me/submissions/6549ec01-fa4f-45d3-9674-33d44f198a5b

import Mathlib
import Definitions.hex_df.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDegree
import Definitions.hex_90.hex_6d.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDescent
import Theorems.hex_e4.hex_7a.Thm_GroundTheory_Arith_Abelian_Isogeny_ext_xy
import Theorems.hex_c2.hex_36.Thm_GroundTheory_Arith_Abelian_Isogeny_map_x
import Theorems.hex_bd.hex_a8.Thm_GroundTheory_Arith_Abelian_Isogeny_map_y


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
variable {F F' : Type u} [Field F] [Field F'] (σ : F →+* F')
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
namespace GroundTheory.Global
namespace _root_.GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (ψ : Isogeny (E.map σ) (E'.map σ))
    (x y : E.toAffine.FunctionField) (hx : ffMap σ E x = ψ.x) (hy : ffMap σ E y = ψ.y) :
    (Isogeny.ofMap σ ψ x y hx hy).map σ = ψ :=
  Isogeny.ext_xy (by rw [Isogeny.map_x]; exact hx) (by rw [Isogeny.map_y]; exact hy)
end _root_.GroundTheory.Arith.Abelian.Isogeny
end GroundTheory.Global
