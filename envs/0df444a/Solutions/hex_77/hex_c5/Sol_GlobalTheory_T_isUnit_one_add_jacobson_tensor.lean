-- Prove2me | solution 1 for GlobalTheory.T.isUnit_one_add_jacobson_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:58:10.003805+00:00
-- url     : https://prove2.me/submissions/16e18fa4-4409-4a4a-bf20-9b5186f009eb

import Mathlib
import Definitions.hex_86.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitOneAddJacobsonTensor
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_30.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitOneAddJacobsonTensorStatement
import Theorems.hex_6b.hex_de.Thm_GlobalTheory_CompanionTheory_JacUnit_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O O' R : Type) [CommRing O] [CommRing O'] [Algebra O O'] [Module.Finite O O'] [CommRing R] [Algebra O R] (x : O' ⊗[O] R), x ∈ Ideal.map (Algebra.TensorProduct.includeRight : R →ₐ[O] O' ⊗[O] R) (⊥ : Ideal R).jacobson → IsUnit (1 + x) := by
  first | exact @GlobalTheory.CompanionTheory.JacUnit.main | exact GlobalTheory.CompanionTheory.JacUnit.main | (intros; apply GlobalTheory.CompanionTheory.JacUnit.main <;> assumption)
end _root_.GlobalTheory.T
