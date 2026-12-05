-- Prove2me | solution 1 for GlobalTheory.T.norm_sh_sum_sub_sum_sh_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:31:23.378609+00:00
-- url     : https://prove2.me/submissions/bbbfbca4-d660-4827-82ea-6e31c4a9baa5

import Mathlib
import Definitions.hex_e6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltSumSubLe
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_a2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltSumSubLeStatement
import Theorems.hex_48.hex_78.Thm_GlobalTheory_untilt_sum_sub_le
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
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (ι : Type) (s : Finset ι) (r : ℝ) (x : ι → Fl l), 0 ≤ r → (∀ i ∈ s, ‖sh (x i)‖ ≤ r) → ‖sh (∑ i ∈ s, x i) - ∑ i ∈ s, sh (x i)‖ ≤ ‖(l : ℂ_[l])‖ * r ∧ ‖sh (∑ i ∈ s, x i)‖ ≤ r := by
  first | exact @GlobalTheory.untilt_sum_sub_le | exact GlobalTheory.untilt_sum_sub_le | (intros; apply GlobalTheory.untilt_sum_sub_le <;> assumption)
