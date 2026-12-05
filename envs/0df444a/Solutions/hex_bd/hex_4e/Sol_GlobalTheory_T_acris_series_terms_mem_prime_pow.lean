-- Prove2me | solution 1 for GlobalTheory.T.acris_series_terms_mem_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:19:52.915352+00:00
-- url     : https://prove2.me/submissions/704cdbd6-7b76-48e3-8886-bf9f62de4635

import Mathlib
import Definitions.hex_58.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisSeriesTermsMemPrimePow
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_d3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisSeriesTermsMemPrimePowStatement
import Theorems.hex_4d.hex_e1.Thm_GlobalTheory_PSer_terms_mem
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
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (h : ℕ) (x : Fl l), 2 ≤ h → ‖sh x‖ ≤ ‖(l : ℂ_[l])‖ → ∃ c : ℤ → Acris l, (∀ n : ℤ, (l : Acris l) ^ n.natAbs ∣ c n) ∧ ∀ n : ℤ, (l : Acris l) ^ n.toNat * c n = (l : Acris l) ^ (-n).toNat * algebraMap (Ainf l) (Acris l) (tm (pw (n * h) x)) := by
  first | exact @GlobalTheory.PSer.terms_mem | exact GlobalTheory.PSer.terms_mem | (intros; apply GlobalTheory.PSer.terms_mem <;> assumption)
