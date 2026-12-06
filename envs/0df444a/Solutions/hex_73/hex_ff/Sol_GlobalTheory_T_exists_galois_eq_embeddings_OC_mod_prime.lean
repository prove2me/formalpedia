-- Prove2me | solution 1 for GlobalTheory.T.exists_galois_eq_embeddings_OC_mod_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:22:34.419658+00:00
-- url     : https://prove2.me/submissions/2d1a1d5f-9b3e-443e-a8cf-b88eec6e7c79

import Mathlib
import Definitions.hex_2f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisEqEmbeddingsOCModPrime
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_2c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisEqEmbeddingsOCModPrimeStatement
import Theorems.hex_70.hex_e2.Thm_GlobalTheory_EmbTwo_exists_gal_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (D : Type) [CommRing D] [IsDomain D] (θ₁ θ₂ : OC l →+* D), Function.Injective θ₁ → Function.Injective θ₂ → (∀ r : ↥(OL K), θ₁ (intToOC K r) = θ₂ (intToOC K r)) → ∃ g : ↥(GK K), (∀ y : OC l, (∃ z : Om l, (y : ℂ_[l]) = (z : ℂ_[l])) → θ₂ y = θ₁ (Per.σO (g : GQ l) y)) ∧ ∀ y : OC l, ((l : ℕ) : D) ∣ θ₂ y - θ₁ (Per.σO (g : GQ l) y) := by
  first | exact @GlobalTheory.EmbTwo.exists_gal_eq | exact GlobalTheory.EmbTwo.exists_gal_eq | (intros; apply GlobalTheory.EmbTwo.exists_gal_eq <;> assumption)
end _root_.GlobalTheory.T
