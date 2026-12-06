-- Prove2me | solution 1 for GlobalTheory.UnitaryTrick.HasModel.add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:51:33.156716+00:00
-- url     : https://prove2.me/submissions/b6f69140-3b23-4ed5-a7e7-94b832594183

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightModuleUnitaryForm
import Theorems.hex_d7.hex_1d.Thm_GlobalTheory_UnitaryTrick_kron_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
open Matrix
open scoped Kronecker
open GlobalTheory GlobalTheory.UnitaryTrick
variable {R S : ℕ}
theorem solution {Λ M : Ix R S → ℚ} (h : HasModel Λ) (h' : HasModel M) : HasModel (Λ + M) := by
  obtain ⟨X, _, _, ρ, u, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨Y, _, _, σ, w, k1, k2, k3, k4, k5⟩ := h'
  let τ : Mat R S →ₗ[ℂ] Matrix (X × Y) (X × Y) ℂ :=
    { toFun := fun Z => ρ Z ⊗ₖ 1 + 1 ⊗ₖ σ Z
      map_add' := fun Z Z' => by simp only [map_add, add_kronecker, kronecker_add]; abel
      map_smul' := fun c Z => by simp only [map_smul, smul_kronecker, kronecker_smul, RingHom.id_apply, smul_add] }
  have hτ : ∀ Z, τ Z = ρ Z ⊗ₖ 1 + 1 ⊗ₖ σ Z := fun _ => rfl
  refine ⟨X × Y, inferInstance, inferInstance, τ, fun x => u x.1 * w x.2, fun A B hA hB => ?_, fun a b => ?_,
    fun h0 => ?_, fun a => ?_, fun a b hab => ?_⟩
  · rw [hτ, hτ, hτ, h1 A B hA hB, k1 A B hA hB]
    have e1 : ∀ P Q : Matrix X X ℂ, (P - Q) ⊗ₖ (1 : Matrix Y Y ℂ) = P ⊗ₖ 1 - Q ⊗ₖ 1 := fun P Q => by
      ext i j; simp [sub_mul]
    have e2 : ∀ P Q : Matrix Y Y ℂ, (1 : Matrix X X ℂ) ⊗ₖ (P - Q) = 1 ⊗ₖ P - 1 ⊗ₖ Q := fun P Q => by
      ext i j; simp [mul_sub]
    simp only [add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, e1, e2]
    abel
  · rw [hτ, hτ, conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, h2, k2, conjTranspose_one,
      conjTranspose_one]
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 h3
    obtain ⟨y, hy⟩ := Function.ne_iff.1 k3
    exact mul_ne_zero hx hy (congrFun h0 (x, y))
  · rw [hτ, add_mulVec, kron_mulVec, kron_mulVec, h4, k4, one_mulVec, one_mulVec]
    ext x
    simp
    ring
  · rw [hτ, add_mulVec, kron_mulVec, kron_mulVec, h5 a b hab, k5 a b hab]
    ext x
    simp
