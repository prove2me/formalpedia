-- Prove2me | solution 1 for GlobalTheory.T.unitary_glModule_proj_dual_tensor_level_add_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:08:20.933554+00:00
-- url     : https://prove2.me/submissions/52c19377-2ab9-4808-aba3-aecf480a97d9

import Mathlib
import Definitions.hex_1a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGlModuleProjDualTensorLevelAddTwo
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_b0.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGlModuleProjDualTensorLevelAddTwoStatement
import Theorems.hex_73.hex_94.Thm_GlobalTheory_algTens_pr_single_lev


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
theorem _root_.solution : ∀ (M : Type) [NormedAddCommGroup M] [InnerProductSpace ℂ M] (n : ℕ) (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (N : Fin n → Type) [∀ s, NormedAddCommGroup (N s)] [∀ s, InnerProductSpace ℂ (N s)] (F : ∀ s, Fin n → Fin n → Module.End ℂ (N s)) (io : ∀ s, N s →ₗ[ℂ] (Fin n → M)) (pr : ∀ s, (Fin n → M) →ₗ[ℂ] N s) (μ : Fin n → ℝ) (kk j : ℕ) (bv : ℝ) (w : M), IsMod ε E μ → (∀ s, IsMod ε (F s) (μ - Pi.single s 1)) → AlgTens ε E N F io pr → Shape ε kk μ bv → j ≤ 4 * n ^ 2 → Lev ε E μ j w → ∀ c s, Lev ε (F s) (μ - Pi.single s 1) (j + 2) (pr s (Pi.single c w)) := by
  first | exact @GlobalTheory.algTens_pr_single_lev | exact GlobalTheory.algTens_pr_single_lev | (intros; apply GlobalTheory.algTens_pr_single_lev <;> assumption)
end _root_.GlobalTheory.T
