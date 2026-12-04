-- Prove2me | solution 1 for GlobalTheory.T.norm_tiltUntilt_le_of_frobeniusSeries_size_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:10:43.43934+00:00
-- url     : https://prove2.me/submissions/c1fd2e87-cd79-4134-af9b-25cd19212582

import Mathlib
import Definitions.hex_68.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormTiltUntiltLeOfFrobeniusSeriesSizeLe
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_73.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormTiltUntiltLeOfFrobeniusSeriesSizeLeStatement
import Theorems.hex_49.hex_53.Thm_GlobalTheory_PSer_norm_sh_le_of_lam_le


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (h : ℕ) (ρ : ℝ) (x : Fl l), 2 ≤ h → 0 ≤ ρ → ρ < 1 → ‖sh x‖ < 1 → (∀ j : ℕ, j < 2 → ‖lam h j x‖ ≤ gam l h j ρ) → ‖sh x‖ ≤ ρ := by
  first | exact @GlobalTheory.PSer.norm_sh_le_of_lam_le | exact GlobalTheory.PSer.norm_sh_le_of_lam_le | (intros; apply GlobalTheory.PSer.norm_sh_le_of_lam_le <;> assumption)
end _root_.GlobalTheory.T
