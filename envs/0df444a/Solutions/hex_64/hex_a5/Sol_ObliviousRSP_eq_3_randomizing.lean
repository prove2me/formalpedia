-- Prove2me | solution 1 for ObliviousRSP.eq_3_randomizing
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:07:53.605522+00:00
-- url     : https://prove2.me/submissions/91c2c835-c248-4e67-98a9-141ce23ccf27

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_7d.hex_4b.Def_ObliviousRSP_pureState
import Definitions.hex_41.hex_c9.Def_ObliviousRSP_IsPOVM
import Definitions.hex_98.hex_bb.Def_ObliviousRSP_bobState
import Definitions.hex_94.hex_02.Def_ObliviousRSP_IsObliviousRSP
import Definitions.hex_c1.hex_a8.Def_ObliviousRSP_IsGeneric

open scoped Kronecker Matrix

namespace ObliviousRSP.Eq3Aux

theorem bobState_eq {σ : Type} [Fintype σ] [DecidableEq σ] (E : Matrix σ σ ℂ) :
    bobState E = (Fintype.card σ : ℂ)⁻¹ • Eᵀ := by
  ext k l
  simp only [bobState, WildeQIT.partialTraceLeft, maxEnt, Matrix.of_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul, Fintype.sum_prod_type]
  simp [ite_and, mul_comm, Finset.sum_ite_eq']

theorem hasSum_bobState {σ M : Type} [Fintype σ] [DecidableEq σ] (E' : M → Matrix σ σ ℂ)
    (hE : IsPOVM E') :
    HasSum (fun m => bobState (E' m)) ((Fintype.card σ : ℂ)⁻¹ • (1 : Matrix σ σ ℂ)) := by
  simp only [bobState_eq]
  have h1 : HasSum (fun m => (E' m)ᵀ) (1 : Matrix σ σ ℂ)ᵀ :=
    hE.2.map (Matrix.transposeLinearEquiv σ σ ℂ ℂ).toLinearMap.toContinuousLinearMap
      (LinearMap.continuous_of_finiteDimensional _)
  rw [Matrix.transpose_one] at h1
  exact h1.const_smul _

theorem trace_pureState {ι : Type} [Fintype ι] (ψ : ι → ℂ) :
    (pureState ψ).trace = star ψ ⬝ᵥ ψ := by
  simp [pureState, Matrix.trace, Matrix.vecMulVec_apply, dotProduct, mul_comm]

end ObliviousRSP.Eq3Aux

open ObliviousRSP in
theorem solution {ι σ M : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {K : M → Type} [∀ m, Fintype (K m)] [∀ m, DecidableEq (K m)]
    {S : Set (ι → ℂ)} {E : (ι → ℂ) → M → Matrix σ σ ℂ} {V : (m : M) → Matrix (ι × K m) σ ℂ}
    {p : M → ℝ} {b : (m : M) → Matrix (K m) (K m) ℂ}
    (hS : IsGeneric S) (h : IsObliviousRSP S E V p b) (X : Matrix ι ι ℂ) :
    HasSum (fun m => (p m : ℂ) • ((V m)ᴴ * (X ⊗ₖ b m) * V m))
      ((X.trace / (Fintype.card σ : ℂ)) • (1 : Matrix σ σ ℂ)) := by
  let P : Submodule ℂ (Matrix ι ι ℂ) :=
    { carrier := {X | HasSum (fun m => (p m : ℂ) • ((V m)ᴴ * (X ⊗ₖ b m) * V m))
        ((X.trace / (Fintype.card σ : ℂ)) • (1 : Matrix σ σ ℂ))}
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul,
          smul_zero, Matrix.trace_zero, zero_div, zero_smul]
        exact hasSum_zero
      add_mem' := by
        intro A B hA hB
        simp only [Set.mem_ofPred_eq] at *
        have := hA.add hB
        convert this using 1
        · ext1 m
          rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, smul_add]
        · rw [Matrix.trace_add, add_div, add_smul]
      smul_mem' := by
        intro c A hA
        simp only [Set.mem_ofPred_eq] at *
        have := hA.const_smul c
        convert this using 1
        · ext1 m
          rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, smul_comm]
        · rw [Matrix.trace_smul, smul_eq_mul, mul_div_assoc, mul_smul] }
  have hsub : pureState '' S ⊆ (P : Set (Matrix ι ι ℂ)) := by
    rintro _ ⟨ψ, hψ, rfl⟩
    show HasSum _ _
    have hb : ∀ m, (p m : ℂ) • ((V m)ᴴ * (pureState ψ ⊗ₖ b m) * V m) = bobState (E ψ m) := by
      intro m
      have h2 := congrArg (fun Y => (V m)ᴴ * Y * V m) (h.faithful_oblivious ψ hψ m)
      rw [Matrix.mul_smul, Matrix.smul_mul] at h2
      rw [← h2, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, h.isometry m,
        Matrix.mul_one, ← Matrix.mul_assoc, h.isometry m, Matrix.one_mul]
    simp only [hb]
    rw [Eq3Aux.trace_pureState, hS.1 ψ hψ, one_div]
    exact Eq3Aux.hasSum_bobState _ (h.povm ψ hψ)
  have hP : P = ⊤ := by
    rw [eq_top_iff, ← hS.2, Submodule.span_le]
    exact hsub
  have hX : X ∈ P := hP ▸ Submodule.mem_top
  exact hX
