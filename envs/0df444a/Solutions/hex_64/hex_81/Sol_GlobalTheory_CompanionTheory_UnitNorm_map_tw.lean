-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitNorm.map_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:14:16.9628+00:00
-- url     : https://prove2.me/submissions/6e183508-bbcb-4799-b63f-23b15d93e634

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_30.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitOneAddJacobsonTensorStatement
import Definitions.hex_26.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFiniteAlgebraJacobsonRadicalStatement
import Definitions.hex_eb.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteModuleAdicCompleteStatement
import Definitions.hex_90.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorIdealMapInjectiveStatement
import Definitions.hex_d3.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapCongruenceStatement
import Definitions.hex_76.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CyclicAlgebraHilbertNinetyStatement
import Definitions.hex_2d.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapThirdProperty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open IsLocalRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitNorm
noncomputable section
variable {O O' R : Type} [CommRing O] [CommRing O'] [Algebra O O'] [CommRing R] [Algebra O R]
namespace GlobalTheory.CompanionTheory.UnitNorm
theorem _root_.solution (τ : O' ≃ₐ[O] O') (j : ℕ) (s : O' ⊗[O] R) :
    Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id O R) (tw τ j s) = tw τ (j + 1) s := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    simp only [GlobalTheory.CompanionTheory.UnitNorm.tw, Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe,
      AlgHom.id_apply, pow_succ', AlgEquiv.mul_apply]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]
end GlobalTheory.CompanionTheory.UnitNorm
