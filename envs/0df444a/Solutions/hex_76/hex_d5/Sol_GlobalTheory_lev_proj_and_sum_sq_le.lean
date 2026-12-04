-- Prove2me | solution 1 for GlobalTheory.lev_proj_and_sum_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:30:20.686545+00:00
-- url     : https://prove2.me/submissions/4ecfb07a-57aa-48c2-bb1d-5eb4b41e8b73

import Mathlib
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_b0.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGlModuleProjDualTensorLevelAddTwoStatement
import Definitions.hex_d3.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumNormSqProjectionsTensorUnitaryGlLeStatement
import Definitions.hex_e2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGlProjectionLevelSumSqLe
import Theorems.hex_e7.hex_7d.Thm_GlobalTheory_T_sum_normSq_projections_tensor_unitary_gl_le
import Theorems.hex_6f.hex_31.Thm_GlobalTheory_T_unitary_glModule_proj_dual_tensor_level_add_two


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
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (M : Type) [NormedAddCommGroup M] [InnerProductSpace ℂ M] (n : ℕ) (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (N : Fin n → Type) [∀ s, NormedAddCommGroup (N s)] [∀ s, InnerProductSpace ℂ (N s)] (F : ∀ s, Fin n → Fin n → Module.End ℂ (N s)) (io : ∀ s, N s →ₗ[ℂ] (Fin n → M)) (pr : ∀ s, (Fin n → M) →ₗ[ℂ] N s) (μ : Fin n → ℝ) (kk j : ℕ) (bv : ℝ) (w : M), IsMod ε E μ → (∀ s, IsMod ε (F s) (μ - Pi.single s 1)) → AlgTens ε E N F io pr → Shape ε kk μ bv → j ≤ 4 * n ^ 2 → Lev ε E μ j w → ∀ c, (∀ s, Lev ε (F s) (μ - Pi.single s 1) (j + 2) (pr s (Pi.single c w))) ∧ ∑ s, ‖pr s (Pi.single c w)‖ ^ 2 ≤ (6 * bv) ^ (2 * (n + 1 - kk)) * ‖w‖ ^ 2 := by
  intro M _ _ n ε E N _ _ F io pr μ kk j bv w h1 h2 h3 h4 h5 h6 c
  exact ⟨GlobalTheory.T.unitary_glModule_proj_dual_tensor_level_add_two M n ε E N F io pr μ kk j bv w h1 h2 h3 h4 h5 h6 c,
    GlobalTheory.T.sum_normSq_projections_tensor_unitary_gl_le M n ε E N F io pr μ kk j bv w h1 h2 h3 h4 h5 h6 c⟩
end GlobalTheory
