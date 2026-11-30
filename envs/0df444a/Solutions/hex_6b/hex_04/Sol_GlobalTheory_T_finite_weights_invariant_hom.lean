-- Prove2me | solution 1 for GlobalTheory.T.finite_weights_invariant_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:26:44.582071+00:00
-- url     : https://prove2.me/submissions/13aef6bc-dce9-4bba-9b66-8c14659571a7

import Mathlib
import Definitions.hex_74.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteWeightsInvariantHom
import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_c0.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteWeightsInvariantHomStatement
import Theorems.hex_76.hex_46.Thm_GlobalTheory_CompanionTheory_RealCountG_InjG_eq_zero_of_hw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V) (σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)), IsPair E1 E2 → IsDerivK σ (kF E1 E2) → ∀ (E : KMod n) (G : Fin n → Fin n → Module.End ℂ (E.V →L[ℂ] ℂ)), IsDualFam E G → (⨆ μ, wtDual E μ) = ⊤ → ∀ M : Finset (Fin n → ℤ), (∀ (ν : Fin n → ℤ) (v : V), v ≠ 0 → v ∈ hwSp E1 E2 (wtR ν) → wtDual E ν ≠ ⊥ → ν ∈ M) → ∀ t ∈ invA σ E, (∀ μ ∈ M, ∀ ξ ∈ hwOf G (wtR μ), t ξ = 0) → t = 0 := by
  first | exact @GlobalTheory.CompanionTheory.RealCountG.InjG.eq_zero_of_hw | exact GlobalTheory.CompanionTheory.RealCountG.InjG.eq_zero_of_hw | (intros; apply GlobalTheory.CompanionTheory.RealCountG.InjG.eq_zero_of_hw <;> assumption)
end _root_.GlobalTheory.T
