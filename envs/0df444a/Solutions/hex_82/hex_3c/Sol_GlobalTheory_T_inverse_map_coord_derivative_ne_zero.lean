-- Prove2me | solution 1 for GlobalTheory.T.inverse_map_coord_derivative_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:32:09.928491+00:00
-- url     : https://prove2.me/submissions/29b243c9-7a6a-44ab-a29c-4929e7e3b0bb

import Mathlib
import Definitions.hex_ca.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseMapCoordDerivativeNeZero
import Definitions.hex_7f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseMapCoordDerivativeNeZeroStatement
import Theorems.hex_ca.hex_70.Thm_GlobalTheory_localBiholom_partial_ne_zero_of_vanishing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {e : ℕ} (T S : (Fin e → ℂ) → (Fin e → ℂ)) (z0 : Fin e → ℂ) (j k : Fin e), DifferentiableAt ℂ T z0 → DifferentiableAt ℂ S (T z0) → S (T z0) = z0 → (∀ᶠ w in 𝓝 (T z0), T (S w) = w) → z0 k = 0 → (∀ᶠ z in 𝓝 z0, z k = 0 → T z j = 0) → fderiv ℂ (fun z => T z j) z0 (Pi.single k 1) ≠ 0 := by
  first | exact @GlobalTheory.localBiholom_partial_ne_zero_of_vanishing | exact GlobalTheory.localBiholom_partial_ne_zero_of_vanishing | (intros; apply GlobalTheory.localBiholom_partial_ne_zero_of_vanishing <;> assumption)
end _root_.GlobalTheory.T
