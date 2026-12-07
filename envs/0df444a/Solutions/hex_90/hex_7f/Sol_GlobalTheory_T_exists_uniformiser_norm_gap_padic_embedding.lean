-- Prove2me | solution 1 for GlobalTheory.T.exists_uniformiser_norm_gap_padic_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:18:24.715014+00:00
-- url     : https://prove2.me/submissions/9d1c5285-ce7d-4cb0-8662-ced9848e58cb

import Mathlib
import Definitions.hex_6b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniformiserNormGapPadicEmbedding
import Mathlib
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NatCastMemPlaceAt
import Definitions.hex_09.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniformiserNormGapPadicEmbeddingStatement
import Theorems.hex_cb.hex_0f.Thm_GlobalTheory_UnifGap_exists_unif_norm_gap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj GlobalTheory.GeoTie
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ_[p]), ∃ ϖ : F, 0 < ‖φ ϖ‖ ∧ ‖φ ϖ‖ < 1 ∧ ∀ c : F, ‖φ c‖ < 1 → ‖φ c‖ ≤ ‖φ ϖ‖ := by
  first | exact @GlobalTheory.UnifGap.exists_unif_norm_gap | exact GlobalTheory.UnifGap.exists_unif_norm_gap | (intros; apply GlobalTheory.UnifGap.exists_unif_norm_gap <;> assumption)
end _root_.GlobalTheory.T
