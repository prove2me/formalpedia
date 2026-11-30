-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.tmul_basis_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:15:03.485925+00:00
-- url     : https://prove2.me/submissions/3c28eef0-b8f5-410c-8ab7-6d77a426ae28

import Mathlib
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_d4.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_IsQuasicoherentTensorOfInvertible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {M M' L : X.Modules} {U V : X.Opens} {s : ((preMod X).obj L).obj (op U)}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {P Q : PMod X} {s : Q.obj (op U)} (hs : IsBasisOn Q U s)
    (h : V ≤ U) :
    Function.Bijective (fun m : P.obj (op V) => (m ⊗ₜ resM Q h s : (P ⊗ Q).obj (op V))) := by
  let eQ := LinearEquiv.ofBijective (LinearMap.toSpanSingleton (ringOn X V) _ (resM Q h s))
    (hs V h)
  let E := (TensorProduct.rid (ringOn X V) (P.obj (op V))).symm ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl _ _) eQ
  have hE : (fun m : P.obj (op V) => (m ⊗ₜ resM Q h s : (P ⊗ Q).obj (op V))) = E := by
    funext m
    change m ⊗ₜ resM Q h s = m ⊗ₜ ((1 : ringOn X V) • resM Q h s)
    rw [one_smul]
  rw [hE]
  exact E.bijective
end GroundTheory.Arith.SchemeCoh
