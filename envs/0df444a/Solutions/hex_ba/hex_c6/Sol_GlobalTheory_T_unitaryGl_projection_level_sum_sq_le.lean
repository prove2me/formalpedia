-- Prove2me | solution 1 for GlobalTheory.T.unitaryGl_projection_level_sum_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:43:54.745038+00:00
-- url     : https://prove2.me/submissions/2c02328a-2c5a-45bd-bf3c-9e5d90e882e5

import Mathlib
import Definitions.hex_e2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGlProjectionLevelSumSqLe
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_31.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGlProjectionLevelSumSqLeStatement
import Theorems.hex_76.hex_d5.Thm_GlobalTheory_lev_proj_and_sum_sq_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset BranchingSupport Formalism.REAL Formalism.QuantumDeterminants
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (M : Type) [NormedAddCommGroup M] [InnerProductSpace ℂ M] (n : ℕ) (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (N : Fin n → Type) [∀ s, NormedAddCommGroup (N s)] [∀ s, InnerProductSpace ℂ (N s)] (F : ∀ s, Fin n → Fin n → Module.End ℂ (N s)) (io : ∀ s, N s →ₗ[ℂ] (Fin n → M)) (pr : ∀ s, (Fin n → M) →ₗ[ℂ] N s) (μ : Fin n → ℝ) (kk j : ℕ) (bv : ℝ) (w : M), IsMod ε E μ → (∀ s, IsMod ε (F s) (μ - Pi.single s 1)) → AlgTens ε E N F io pr → Shape ε kk μ bv → j ≤ 4 * n ^ 2 → Lev ε E μ j w → ∀ c, (∀ s, Lev ε (F s) (μ - Pi.single s 1) (j + 2) (pr s (Pi.single c w))) ∧ ∑ s, ‖pr s (Pi.single c w)‖ ^ 2 ≤ (6 * bv) ^ (2 * (n + 1 - kk)) * ‖w‖ ^ 2 := by
  first | exact @GlobalTheory.lev_proj_and_sum_sq_le | exact GlobalTheory.lev_proj_and_sum_sq_le | (intros; apply GlobalTheory.lev_proj_and_sum_sq_le <;> assumption)
end _root_.GlobalTheory.T
