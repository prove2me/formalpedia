-- Prove2me | solution 1 for GlobalTheory.T.unipotent_matrix_coefficients_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:13.226546+00:00
-- url     : https://prove2.me/submissions/ea40a1b2-49e2-4628-9374-5c92d2cf1d06

import Mathlib
import Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixCoefficientsMem
import Mathlib
import Definitions.hex_5d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixCoefficientsMemStatement
import Theorems.hex_8d.hex_5b.Thm_GlobalTheory_CommRepBlocks_coeff_mem_of_blocks


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [CommGroup G] [TopologicalSpace G] (H : Set G) (S : Submodule ℂ (G → ℂ)), (∀ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (χ : G → ℂ), (∀ s, IsNilpotent (ρ s - χ s • (1 : Matrix (Fin d) (Fin d) ℂ))) → (∀ γ ∈ H, ρ γ = 1) → (∀ i j, Continuous fun s => ρ s i j) → ∀ i j, (fun s => ρ s i j) ∈ S) → ∀ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ), (∀ γ ∈ H, ρ γ = 1) → (∀ i j, Continuous fun s => ρ s i j) → ∀ i j, (fun s => ρ s i j) ∈ S := by
  first | exact @GlobalTheory.CommRepBlocks.coeff_mem_of_blocks | exact GlobalTheory.CommRepBlocks.coeff_mem_of_blocks | (intros; apply GlobalTheory.CommRepBlocks.coeff_mem_of_blocks <;> assumption)
end _root_.GlobalTheory.T
