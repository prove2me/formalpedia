-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitNorm.nrm_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:14:18.710427+00:00
-- url     : https://prove2.me/submissions/b40562a6-9c3a-40bf-bae2-61904a8b8653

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
theorem _root_.solution (ℓ : ℕ) (τ : O' ≃ₐ[O] O') (x y : O' ⊗[O] R) :
    nrm ℓ τ (x * y) = nrm ℓ τ x * nrm ℓ τ y := by
  simp only [GlobalTheory.CompanionTheory.UnitNorm.nrm, map_mul, Finset.prod_mul_distrib]
end GlobalTheory.CompanionTheory.UnitNorm
