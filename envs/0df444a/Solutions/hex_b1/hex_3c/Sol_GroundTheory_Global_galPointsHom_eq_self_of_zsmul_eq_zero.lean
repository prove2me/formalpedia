-- Prove2me | solution 1 for GroundTheory.Global.galPointsHom_eq_self_of_zsmul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:51:15.914964+00:00
-- url     : https://prove2.me/submissions/d2f694d2-c7ea-460f-b916-f99ae0b3c102

import Mathlib
import Definitions.hex_90.hex_6d.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDescent
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
import Definitions.hex_86.hex_8e.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
import Theorems.hex_0b.hex_b8.Thm_GroundTheory_Global_isAlgebraic_of_zsmul_eq_zero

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
namespace GroundTheory.Global
theorem _root_.solution (g : Ω ≃ₐ[F] Ω)
    (hg : ∀ z : Ω, IsAlgebraic F z → g z = z) {n : ℤ} (hn : n ≠ 0)
    {R : (E.baseChange Ω).toAffine.Point} (hR : n • R = 0) : galPointsHom F Ω E g R = R := by
  cases R with
  | zero => exact map_zero _
  | some x y h =>
    obtain ⟨hx, hy⟩ := isAlgebraic_of_zsmul_eq_zero hn h hR
    exact galPointsHom_some_eq_self F Ω E h (hg x hx) (hg y hy)
end GroundTheory.Global
