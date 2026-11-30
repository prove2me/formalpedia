-- Prove2me | solution 1 for GlobalTheory.T.tendsto_untiltFrobeniusSeries_term_norms_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:32:04.418464+00:00
-- url     : https://prove2.me/submissions/8f70f884-f332-4305-b99d-e5440c512b71

import Mathlib
import Definitions.hex_d3.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoUntiltFrobeniusSeriesTermNormsZero
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_29.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoUntiltFrobeniusSeriesTermNormsZeroStatement
import Theorems.hex_a9.hex_e3.Thm_GlobalTheory_psers_terms_tendsto_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (h j : ℕ) (r : ℝ), 1 ≤ h → 0 ≤ r → r < 1 → Filter.Tendsto (fun n : ℤ => ‖(l : ℂ_[l])‖ ^ (-n) * r ^ ((l : ℝ) ^ (n * h + j : ℤ))) Filter.cofinite (nhds 0) := by
  first | exact @GlobalTheory.psers_terms_tendsto_zero | exact GlobalTheory.psers_terms_tendsto_zero | (intros; apply GlobalTheory.psers_terms_tendsto_zero <;> assumption)
end _root_.GlobalTheory.T
