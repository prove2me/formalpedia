-- Prove2me | solution 1 for GroundTheory.Global.ringHom_ext_functionField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:10:57.692888+00:00
-- url     : https://prove2.me/submissions/4ccb618b-3979-47c7-8ee9-640205d6ba60

import Mathlib
import Definitions.hex_ae.hex_5c.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstantField
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Theorems.hex_2c.hex_61.Thm_GroundTheory_Arith_Abelian_algHom_ext_gen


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
variable {F F' : Type u} [Field F] [Field F'] (σ : F →+* F') (E : WeierstrassCurve F)
namespace GroundTheory.Global
theorem _root_.solution {W : WeierstrassCurve F} {L : Type*} [Field L]
    {f g : W.toAffine.FunctionField →+* L}
    (hc : ∀ a : F, f (algebraMap F _ a) = g (algebraMap F _ a)) (hx : f (genX W) = g (genX W))
    (hy : f (genY W) = g (genY W)) : f = g := by
  let _ : Algebra F L := (f.comp (algebraMap F W.toAffine.FunctionField)).toAlgebra
  let f' : W.toAffine.FunctionField →ₐ[F] L := { f with commutes' := fun a => rfl }
  let g' : W.toAffine.FunctionField →ₐ[F] L := { g with commutes' := fun a => (hc a).symm }
  have e : f' = g' := algHom_ext_gen W hx hy
  ext z
  exact DFunLike.congr_fun e z
end GroundTheory.Global
