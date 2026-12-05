-- Prove2me | solution 1 for GlobalTheory.T.exists_field_element_relative_approx_completions
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:12:36.560215+00:00
-- url     : https://prove2.me/submissions/0ed4792d-ec70-49fd-9e17-e07a6d23b354

import Mathlib
import Definitions.hex_4d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFieldElementRelativeApproxCompletions
import Mathlib
import Definitions.hex_0f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFieldElementRelativeApproxCompletionsStatement
import Theorems.hex_01.hex_37.Thm_GlobalTheory_WeakApprox_exists_units_approx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [NumberField L] (R : Finset (HeightOneSpectrum (𝓞 L))) (z : ∀ P : HeightOneSpectrum (𝓞 L), P.adicCompletion L), (∀ P ∈ R, z P ≠ 0) → ∃ k : Lˣ, ∀ P ∈ R, Valued.v (z P - algebraMap L (P.adicCompletion L) (k : L)) ≤ WithZero.exp (-1 : ℤ) * Valued.v (z P) := by
  first | exact @GlobalTheory.WeakApprox.exists_units_approx | exact GlobalTheory.WeakApprox.exists_units_approx | (intros; apply GlobalTheory.WeakApprox.exists_units_approx <;> assumption)
