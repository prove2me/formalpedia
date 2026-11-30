-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.degree_mapOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:35:48.769287+00:00
-- url     : https://prove2.me/submissions/f10810a6-ccee-49b2-be7c-5cbc2c9b7cae

import Mathlib
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Definitions.hex_df.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDegree
import Theorems.hex_19.hex_e6.Thm_GroundTheory_Arith_Abelian_Isogeny_degree_map
import Theorems.hex_08.hex_47.Thm_GroundTheory_Arith_Abelian_Isogeny_degree_congr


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
open scoped Polynomial.Bivariate
universe u
variable {F F' : Type u} [Field F] [Field F'] (σ : F →+* F')
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
namespace GroundTheory.Global
namespace _root_.GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution {D D' : WeierstrassCurve F'}
    [D.IsElliptic] [D'.IsElliptic] (hE : E.map σ = D) (hE' : E'.map σ = D') (φ : Isogeny E E') :
    (φ.mapOf σ hE hE').degree = φ.degree := by
  rw [Isogeny.mapOf, Isogeny.degree_congr, Isogeny.degree_map]
end _root_.GroundTheory.Arith.Abelian.Isogeny
end GroundTheory.Global
