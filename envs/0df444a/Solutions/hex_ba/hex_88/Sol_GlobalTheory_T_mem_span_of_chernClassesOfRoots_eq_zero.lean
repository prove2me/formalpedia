-- Prove2me | solution 1 for GlobalTheory.T.mem_span_of_chernClassesOfRoots_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:13:22.088364+00:00
-- url     : https://prove2.me/submissions/e1fc1e58-0219-4d9d-baef-faf30b93cbbd

import Mathlib
import Definitions.hex_87.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSpanOfChernClassesOfRootsEqZero
import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSpanOfChernClassesOfRootsEqZeroStatement
import Theorems.hex_b8.hex_3c.Thm_GlobalTheory_GrassKernel_mem_span_of_chernRoots_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι : Type} [Fintype ι] (m : ι → ℕ) (Q : MvPolynomial (ι × ℕ) ℝ), chernRoots m Q = 0 → Q ∈ Ideal.span ((Set.range fun τ : ι => (X (τ, 0) - 1 : MvPolynomial (ι × ℕ) ℝ)) ∪ {P | ∃ (τ : ι) (k : ℕ), m τ < k ∧ P = X (τ, k)}) := by
  first | exact @GlobalTheory.GrassKernel.mem_span_of_chernRoots_eq_zero | exact GlobalTheory.GrassKernel.mem_span_of_chernRoots_eq_zero | (intros; apply GlobalTheory.GrassKernel.mem_span_of_chernRoots_eq_zero <;> assumption)
end _root_.GlobalTheory.T
