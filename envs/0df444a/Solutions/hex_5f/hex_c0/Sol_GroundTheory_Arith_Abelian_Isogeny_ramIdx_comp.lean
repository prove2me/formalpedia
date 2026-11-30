-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.ramIdx_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:00:35.557129+00:00
-- url     : https://prove2.me/submissions/5d861b0b-bec4-4770-982c-caad7a003b51

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
import Theorems.hex_24.hex_5e.Thm_GroundTheory_Arith_Abelian_Isogeny_valuationPoint_comap
import Theorems.hex_e9.hex_5b.Thm_GroundTheory_Arith_Abelian_Isogeny_ramIdx_eq_of
import Theorems.hex_c9.hex_3b.Thm_GroundTheory_Arith_Abelian_Isogeny_comap_comp
import Theorems.hex_eb.hex_3d.Thm_GroundTheory_Arith_Abelian_Isogeny_pointMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F]
variable [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic]
  [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
namespace GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (ψ : Isogeny E' E'') (φ : Isogeny E E') :
    (ψ.comp φ).ramIdx = ψ.ramIdx * φ.ramIdx := by
  apply ramIdx_eq_of _ 0
  intro f
  rw [comap_comp, AlgHom.comp_apply, valuationPoint_comap, valuationPoint_comap, pointMap_comp,
    ← pow_mul, mul_comm]
end GroundTheory.Arith.Abelian.Isogeny
