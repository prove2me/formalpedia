-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.map_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:33:05.657383+00:00
-- url     : https://prove2.me/submissions/dab97172-a12a-4638-9d9b-cb688276b9ef

import Mathlib
import Definitions.hex_86.hex_8e.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
import Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField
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
variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [DecidableEq Ω]
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
omit [DecidableEq Ω]
namespace GroundTheory.Global
namespace _root_.GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution {F' : Type u} [Field F'] (σ : F →+* F')
    {φ ψ : Isogeny E E'} (h : φ.map σ = ψ.map σ) : φ = ψ :=
  Isogeny.ext_xy ((ffMap σ E).injective (by rw [← Isogeny.map_x, h, Isogeny.map_x]))
    ((ffMap σ E).injective (by rw [← Isogeny.map_y, h, Isogeny.map_y]))
end _root_.GroundTheory.Arith.Abelian.Isogeny
end GroundTheory.Global
