-- Prove2me | solution 1 for GlobalTheory.CommRepBlocks.coeff_mem_of_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:36:18.810111+00:00
-- url     : https://prove2.me/submissions/d47318a0-11fa-476e-b477-b96a0b7ad835

import Mathlib
import Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixCoefficientsMem
import Theorems.hex_bd.hex_19.Thm_GlobalTheory_CommRepBlocks_coeff_mem_general

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CommRepBlocks
open Module Matrix
variable {G : Type} [CommGroup G] [TopologicalSpace G] (H : Set G) (S : Submodule ℂ (G → ℂ))
namespace GlobalTheory.CommRepBlocks
theorem _root_.solution : ∀ (G : Type) [CommGroup G] [TopologicalSpace G] (H : Set G)
    (S : Submodule ℂ (G → ℂ)), (∀ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (χ : G → ℂ),
      (∀ s, IsNilpotent (ρ s - χ s • (1 : Matrix (Fin d) (Fin d) ℂ))) → (∀ γ ∈ H, ρ γ = 1) →
      (∀ i j, Continuous fun s => ρ s i j) → ∀ i j, (fun s => ρ s i j) ∈ S) →
    ∀ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ), (∀ γ ∈ H, ρ γ = 1) →
      (∀ i j, Continuous fun s => ρ s i j) → ∀ i j, (fun s => ρ s i j) ∈ S := by
  intro G _ _ H S hS d ρ hH hρc i j
  let T : G →* Module.End ℂ (Fin d → ℂ) :=
    ((Matrix.toLinAlgEquiv' : Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] _).toRingEquiv.toMonoidHom).comp ρ
  have hT : ∀ s v, T s v = ρ s *ᵥ v := fun s v => rfl
  have hmain := coeff_mem_general H S hS T
    (fun γ hγ => LinearMap.ext fun v => by simp [hT, hH γ hγ])
    (fun φ v => by
      have hcv : Continuous fun s => ρ s *ᵥ v :=
        continuous_pi fun k => by
          simp only [Matrix.mulVec, dotProduct]
          exact continuous_finset_sum _ fun l _ => (hρc k l).mul continuous_const
      simp only [hT]
      exact (LinearMap.continuous_of_finiteDimensional φ).comp hcv)
    (LinearMap.proj i) (Pi.single j 1)
  have : (fun s => ρ s i j) = fun s => (LinearMap.proj i : (Fin d → ℂ) →ₗ[ℂ] ℂ) (T s (Pi.single j 1)) := by
    funext s
    simp [hT, Matrix.mulVec_single_one]
  rw [this]; exact hmain
end GlobalTheory.CommRepBlocks
