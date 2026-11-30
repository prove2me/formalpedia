-- Prove2me | solution 1 for GroundTheory.Global.bcDiff_omegaAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:10:37.409978+00:00
-- url     : https://prove2.me/submissions/b92cd23b-c62f-4a1c-bf30-ebe589520ed0

import Mathlib
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
import Definitions.hex_1b.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialBaseChange
import Theorems.hex_6d.hex_4f.Thm_GroundTheory_Global_bcDiff_D
import Theorems.hex_fe.hex_49.Thm_GroundTheory_Global_bcDiff_smul
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F F' : Type u} [Field F] [Field F'] [Algebra F F']
variable (E : WeierstrassCurve F) [E.IsElliptic]
variable [DecidableEq F'] {E} {E' : WeierstrassCurve F}
omit [E.IsElliptic] [DecidableEq F']
namespace GroundTheory.Global
theorem _root_.solution (P : (E'.baseChange E.toAffine.FunctionField).toAffine.Point) :
    bcDiff (F' := F') E (omegaAt E' P) =
      omegaAt (E'.baseChange F') (Point.map (W' := E') (bcEmb (F' := F') E) P :
        ((E'.baseChange F').baseChange (E.baseChange F').toAffine.FunctionField).toAffine.Point) := by
  rcases P with _ | ⟨x, y, h⟩
  · show bcDiff E (omegaAt E' 0) = omegaAt (E'.baseChange F') 0
    rw [omegaAt_zero, omegaAt_zero, map_zero]
  · obtain ⟨s, t⟩ := omegaAt_some_spec E' h
    have c1 : ((E'.baseChange F').baseChange (E.baseChange F').toAffine.FunctionField).a₁ =
        bcEmb (F' := F') E (E'.baseChange E.toAffine.FunctionField).a₁ := ((bcEmb (F' := F') E).commutes E'.a₁).symm
    have c2 : ((E'.baseChange F').baseChange (E.baseChange F').toAffine.FunctionField).a₂ =
        bcEmb (F' := F') E (E'.baseChange E.toAffine.FunctionField).a₂ := ((bcEmb (F' := F') E).commutes E'.a₂).symm
    have c3 : ((E'.baseChange F').baseChange (E.baseChange F').toAffine.FunctionField).a₃ =
        bcEmb (F' := F') E (E'.baseChange E.toAffine.FunctionField).a₃ := ((bcEmb (F' := F') E).commutes E'.a₃).symm
    have c4 : ((E'.baseChange F').baseChange (E.baseChange F').toAffine.FunctionField).a₄ =
        bcEmb (F' := F') E (E'.baseChange E.toAffine.FunctionField).a₄ := ((bcEmb (F' := F') E).commutes E'.a₄).symm
    refine (omegaAt_some_eq (E'.baseChange F') _ ?_ ?_).symm
    · rw [c1, c3, ← bcDiff_D, ← s, bcDiff_smul]
      simp only [map_add, map_mul, map_ofNat]
    · rw [c1, c2, c4, ← bcDiff_D, ← t, bcDiff_smul]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
end GroundTheory.Global
