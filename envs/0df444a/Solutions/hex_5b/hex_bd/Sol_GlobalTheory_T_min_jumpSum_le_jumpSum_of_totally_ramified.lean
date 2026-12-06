-- Prove2me | solution 1 for GlobalTheory.T.min_jumpSum_le_jumpSum_of_totally_ramified
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:08:23.449498+00:00
-- url     : https://prove2.me/submissions/ec96f571-e805-4fe0-8967-c8ea33252372

import Mathlib
import Definitions.hex_a9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MinJumpSumLeOfPowMemOfInertiaEqTop
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_70.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MinJumpSumLeOfPowMemOfInertiaEqTopStatement
import Theorems.hex_4c.hex_a9.Thm_GlobalTheory_PMon_Ram_min_jumpSum_le_of_pow_mem_of_inertia_eq_top
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000
theorem solution : ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L] (p E : ℕ) (B C : Subgroup (L ≃ₐ[F] L)), lowerRamificationGroup F L 0 = ⊤ → OrdIs L p E → (∀ σ τ : L ≃ₐ[F] L, σ * τ * σ⁻¹ * τ⁻¹ ∈ C) → (∀ σ : L ≃ₐ[F] L, σ ^ p ∈ C → σ ∈ B) → min (2 * jumpSum (wild F L) ⊤ B) (jumpSum (wild F L) ⊤ B + E) ≤ jumpSum (wild F L) ⊤ C := by
  first | exact @GlobalTheory.PMon.Ram.min_jumpSum_le_of_pow_mem_of_inertia_eq_top | exact GlobalTheory.PMon.Ram.min_jumpSum_le_of_pow_mem_of_inertia_eq_top | (intros; apply GlobalTheory.PMon.Ram.min_jumpSum_le_of_pow_mem_of_inertia_eq_top <;> assumption)
