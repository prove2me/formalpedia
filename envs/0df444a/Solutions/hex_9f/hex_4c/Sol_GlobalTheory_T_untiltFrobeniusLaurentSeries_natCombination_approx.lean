-- Prove2me | solution 1 for GlobalTheory.T.untiltFrobeniusLaurentSeries_natCombination_approx
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:16:33.851962+00:00
-- url     : https://prove2.me/submissions/7de029f7-1818-4880-aa06-f3899c59bf23

import Mathlib
import Definitions.hex_3f.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesNatCombinationApprox
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_16.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesNatCombinationApproxStatement
import Theorems.hex_99.hex_82.Thm_GlobalTheory_PSer_lamsum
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
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (h j d : ℕ) (r : ℝ) (x : Fin d → Fl l) (n : Fin d → ℕ), 1 ≤ h → 0 ≤ r → r < 1 → (∀ a, ‖sh (x a)‖ ≤ r) → ‖sh (∑ a, n a • x a)‖ ≤ r ∧ ‖lam h j (∑ a, n a • x a) - ∑ a, (n a : ℂ_[l]) * lam h j (x a)‖ ≤ ‖(l : ℂ_[l])‖ * gam l h j r := by
  first | exact @GlobalTheory.PSer.lamsum | exact GlobalTheory.PSer.lamsum | (intros; apply GlobalTheory.PSer.lamsum <;> assumption)
