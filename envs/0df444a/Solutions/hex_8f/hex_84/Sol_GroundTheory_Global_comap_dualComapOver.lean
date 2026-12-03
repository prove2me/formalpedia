-- Prove2me | solution 1 for GroundTheory.Global.comap_dualComapOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T00:46:42.674152+00:00
-- url     : https://prove2.me/submissions/278febb5-2355-4fa1-a0a7-176e450deb94

import Mathlib
import Definitions.hex_89.hex_dd.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescentField
import Definitions.hex_df.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDegree
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
import Definitions.hex_0b.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescentBase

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
open Polynomial GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F : Type u} [Field F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
  [E''.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (φ : Isogeny E E') (f : E.toAffine.FunctionField) :
    φ.comap (dualComapOver φ f) = (mulIsogeny E φ.degree (isogeny_degree_ne_zero φ)).comap f := by
  have := φ.comap.equivFieldRange.apply_symm_apply
    ((mulIsogeny E φ.degree (isogeny_degree_ne_zero φ)).comap.codRestrict
      φ.comap.fieldRange.toSubalgebra (mulIsogeny_comap_mem_fieldRange φ) f)
  exact congrArg Subtype.val this
end GroundTheory.Global
