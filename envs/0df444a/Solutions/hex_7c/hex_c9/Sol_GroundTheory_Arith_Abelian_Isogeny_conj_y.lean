-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.conj_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:53:22.656475+00:00
-- url     : https://prove2.me/submissions/ce7d68e4-ac2d-44f4-bf28-44b9bc210f9a

import Mathlib
import Definitions.hex_90.hex_6d.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDescent
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
import Definitions.hex_86.hex_8e.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
import Theorems.hex_a2.hex_a5.Thm_GroundTheory_Global_ffCongr_ffMap_eq_galFF
import Theorems.hex_9a.hex_a1.Thm_GroundTheory_Arith_Abelian_Isogeny_mapOf_y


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
theorem _root_.solution (g : Ω ≃ₐ[F] Ω)
    (ψ : Isogeny (E.baseChange Ω) (E'.baseChange Ω)) : (ψ.conj g).y = galFF E g ψ.y := by
  rw [Isogeny.conj, Isogeny.mapOf_y, ffCongr_ffMap_eq_galFF]
end _root_.GroundTheory.Arith.Abelian.Isogeny
end GroundTheory.Global
