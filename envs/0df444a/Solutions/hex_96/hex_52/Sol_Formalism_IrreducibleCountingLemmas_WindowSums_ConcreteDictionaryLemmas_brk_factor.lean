-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas.brk_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:04:15.818405+00:00
-- url     : https://prove2.me/submissions/5a4888a3-7943-486c-a821-83266c504a11

import Definitions.hex_0e.hex_cb.Def_Formalism_PadicSubsetSums_CentralIdempotents_GL2UnipotentBruhatDecomposition
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Theorems.hex_a3.hex_3d.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_brk_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums
open Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
open PowerSeries
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
theorem _root_.solution (a : ℤ_[l]) :
    ∃ g : PowerSeries ℤ_[l], brk l a = X * g ∧ constantCoeff g = a := by
  refine ⟨PowerSeries.mk fun n => coeff (n + 1) (brk l a), ?_, ?_⟩
  · ext n
    cases n with
    | zero => simp [brk_const]
    | succ m => rw [coeff_succ_X_mul, coeff_mk]
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp [brk, binomialSeries_coeff, coeff_one]
end Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
