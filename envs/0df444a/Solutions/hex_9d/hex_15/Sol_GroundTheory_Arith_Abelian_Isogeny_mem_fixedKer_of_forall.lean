-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.mem_fixedKer_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:07:47.584694+00:00
-- url     : https://prove2.me/submissions/c01630a0-9931-4f6d-aaaa-db9e17f5404e

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_6e.hex_cb.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenySeparable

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
theorem _root_.solution (φ : Isogeny E E') {g : E.toAffine.FunctionField}
    (h : ∀ T ∈ φ.pointHom.ker, translate E T g = g) : g ∈ φ.fixedKer := by
  rw [fixedKer, mem_fixedField_iff]
  rintro _ ⟨T, rfl⟩
  exact h _ T.toAdd.2
end GroundTheory.Arith.Abelian.Isogeny
