-- Prove2me | solution 1 for GlobalTheory.T.finite_of_residue_finite_complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:45:30.653892+00:00
-- url     : https://prove2.me/submissions/38355597-9112-4f10-83d3-5262acaa35d3

import Mathlib
import Definitions.hex_62.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOfResidueFiniteComplete
import Mathlib
import Definitions.hex_12.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOfResidueFiniteCompleteStatement
import Theorems.hex_1e.hex_c0.Thm_GlobalTheory_CompleteNakayamaLocal_finite_of_maximalIdeal_map_eq
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {B R : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [CommRing R] [IsLocalRing R] (ψ : B →+* R), IsAdicComplete (maximalIdeal B) B → IsAdicComplete (maximalIdeal R) R → (maximalIdeal B).map ψ = maximalIdeal R → ((residue R).comp ψ).Finite → ψ.Finite := by
  first | exact @GlobalTheory.CompleteNakayamaLocal.finite_of_maximalIdeal_map_eq | exact GlobalTheory.CompleteNakayamaLocal.finite_of_maximalIdeal_map_eq | (intros; apply GlobalTheory.CompleteNakayamaLocal.finite_of_maximalIdeal_map_eq <;> assumption)
end _root_.GlobalTheory.T
