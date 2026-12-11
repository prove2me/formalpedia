-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfLe.exists_factor_of_exact_isField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T21:00:04.975374+00:00
-- url     : https://prove2.me/submissions/a95ac91f-e043-4b6d-9445-358136f65f3c

import Mathlib
import Definitions.hex_08.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BisimplicialActionSecondFactor
import Definitions.hex_9d.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFactorOfExactIsField
import Theorems.hex_d8.hex_10.Thm_GlobalTheory_CompanionTheory_HopfLe_exists_factor_of_exact_field

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct GlobalTheory.CatCoh MainStatements.Hodge GlobalTheory.CompanionTheory.HodgeCx GlobalTheory.CompanionTheory.HopfLe
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfLe
namespace GlobalTheory.CompanionTheory.HopfLe
theorem _root_.solution {K A B D : Type} [CommRing K] (hK : IsField K)
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup D] [Module K D]
    (f : A →ₗ[K] B) (g : B →ₗ[K] D) (hfg : Function.Exact f g) (μ : B →ₗ[K] K)
    (hμ : ∀ a, μ (f a) = 0) : ∃ ρ : D →ₗ[K] K, μ = ρ ∘ₗ g := by
  letI := hK.toField
  exact exists_factor_of_exact_field f g hfg μ hμ
end GlobalTheory.CompanionTheory.HopfLe
