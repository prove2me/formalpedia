-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.WeightOneEmbedding.bic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:21:19.33866+00:00
-- url     : https://prove2.me/submissions/b3f4a0c7-7e38-422d-975b-bb7bda63ecf4

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_ab.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorBicommutantSpan
import Theorems.hex_70.hex_c3.Thm_PositivityTheory_KB_BlockInvariants_WeightOneEmbedding_inner_embE
import Theorems.hex_fb.hex_53.Thm_PositivityTheory_KB_BlockInvariants_WeightOneEmbedding_comm_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.WeightOneEmbedding
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
namespace PositivityTheory.KB.BlockInvariants.WeightOneEmbedding
theorem _root_.solution (A : Submodule ℂ (Matrix Ω Ω ℂ)) (h1 : (1 : Matrix Ω Ω ℂ) ∈ A)
    (hmul : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A) (hstar : ∀ a ∈ A, aᴴ ∈ A) (T : Matrix Ω Ω ℂ)
    (hT : ∀ Z : Matrix Ω Ω ℂ, (∀ a ∈ A, Z * a = a * Z) → T * Z = Z * T) : T ∈ A := by
  let K : Submodule ℂ (EuclideanSpace ℂ (Ω × Ω)) := A.map (embE : Matrix Ω Ω ℂ ≃ₗ[ℂ] _).toLinearMap
  let P : Matrix Ω Ω ℂ →ₗ[ℂ] Matrix Ω Ω ℂ :=
    (embE : Matrix Ω Ω ℂ ≃ₗ[ℂ] _).symm.toLinearMap ∘ₗ K.starProjection.toLinearMap ∘ₗ
      (embE : Matrix Ω Ω ℂ ≃ₗ[ℂ] _).toLinearMap
  have hPe : ∀ y, embE (P y) = K.starProjection (embE y) := fun y => by
    simp [P]
  have P1 : ∀ y, P y ∈ A := by
    intro y
    obtain ⟨a, ha, e⟩ := Submodule.mem_map.1 (K.starProjection_apply_mem (embE y))
    have : P y = a := by
      apply (embE : Matrix Ω Ω ℂ ≃ₗ[ℂ] _).injective
      rw [hPe]; exact e.symm
    rw [this]; exact ha
  have P2 : ∀ a ∈ A, P a = a := by
    intro a ha
    apply (embE : Matrix Ω Ω ℂ ≃ₗ[ℂ] _).injective
    rw [hPe]
    exact Submodule.starProjection_eq_self_iff.2 (Submodule.mem_map_of_mem ha)
  have P3 : ∀ a ∈ A, ∀ y, P (a * y) = a * P y := by
    intro a ha y
    apply (embE : Matrix Ω Ω ℂ ≃ₗ[ℂ] _).injective
    rw [hPe]
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact Submodule.mem_map_of_mem (hmul a ha _ (P1 y))
    · intro w hw
      obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 hw
      have h0 := Submodule.starProjection_inner_eq_zero (K := K) (embE y)
        (embE (aᴴ * b)) (Submodule.mem_map_of_mem (hmul _ (hstar a ha) b hb))
      rw [← hPe, ← map_sub, inner_embE] at h0
      change inner ℂ (embE (a * y) - embE (a * P y)) (embE b) = 0
      rw [← map_sub, inner_embE, ← mul_sub, conjTranspose_mul, Matrix.mul_assoc]
      exact h0
  have := comm_left A T hT P P3 1
  rw [P2 1 h1, Matrix.mul_one] at this
  rw [← this]
  exact P1 T
end PositivityTheory.KB.BlockInvariants.WeightOneEmbedding
