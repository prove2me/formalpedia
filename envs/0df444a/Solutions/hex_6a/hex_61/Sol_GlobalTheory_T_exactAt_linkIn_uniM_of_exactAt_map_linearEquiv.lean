-- Prove2me | solution 1 for GlobalTheory.T.exactAt_linkIn_uniM_of_exactAt_map_linearEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:16:15.322906+00:00
-- url     : https://prove2.me/submissions/7ae82462-0c5e-49db-9b1f-d3aa3c96b65a

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_8c.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainExactAtMapIff
import Definitions.hex_75.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExactAtLinkInUniMOfExactAtMapLinearEquiv
import Theorems.hex_bc.hex_84.Thm_GlobalTheory_SeqCxLinkEquiv_uniM_map_of_mem
import Theorems.hex_c2.hex_45.Thm_GlobalTheory_SeqCxLinkEquiv_linkIn_map
import Theorems.hex_2d.hex_e5.Thm_GlobalTheory_SeqCxLinkEquiv_exactAt_linkIn_of_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory.SeqCx Matrix
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ψ : M ≃ₗ[R] M) (X : Set M), (∀ x, ψ x ∈ X ↔ x ∈ X) → ∀ (τ : List M) (p : ℕ), ExactAt (linkIn (uniM R M) X (τ.map ψ)) p → ExactAt (linkIn (uniM R M) X τ) p := by
  first
  | exact @GlobalTheory.SeqCxLinkEquiv.exactAt_linkIn_of_map
  | exact @GlobalTheory.SeqCxLinkEquiv.linkIn_map
  | exact @GlobalTheory.SeqCxLinkEquiv.uniM_map_of_mem
end _root_.GlobalTheory.T
