-- Prove2me | solution 1 for HaarUnitaryL.twirl_eq_smul_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:59:59.040471+00:00
-- url     : https://prove2.me/submissions/ebc3d7b4-818a-4c90-9718-70a91abdc096

import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
import Definitions.hex_a9.hex_ab.Def_Quantum_QuantumEntropy_HaarTwirl
import Theorems.hex_c3.hex_e0.Thm_HaarUnitaryCLM_integrable_unitaryConj
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
attribute [local simp] HaarUnitaryCLM.traceOutLeft_toLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutRight_toLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


section
open QuantumState MeasureTheory TensorCFC
open HaarUnitaryCLM
open scoped TensorProduct
namespace HaarUnitaryL
universe u
section Twirl
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ] in
private lemma scalar_of_commutes_unitaries (M : ℋ →L[ℂ] ℋ)
    (hM : ∀ V : unitary (ℋ →L[ℂ] ℋ),
      (V : ℋ →L[ℂ] ℋ) * M = M * (V : ℋ →L[ℂ] ℋ)) :
    ∃ c : ℂ, M = c • (1 : ℋ →L[ℂ] ℋ) := by
  let commutant : Submodule ℂ (ℋ →L[ℂ] ℋ) :=
    { carrier := {A | A * M = M * A}
      zero_mem' := by simp
      add_mem' := by
        intro A B hA hB
        simp only [Set.mem_setOf_eq, add_mul, mul_add]
        rw [hA, hB]
      smul_mem' := by
        intro c A hA
        simp only [Set.mem_setOf_eq, smul_mul_assoc, mul_smul_comm]
        rw [hA] }
  have hspan : Submodule.span ℂ (unitary (ℋ →L[ℂ] ℋ) : Set (ℋ →L[ℂ] ℋ)) ≤ commutant :=
    Submodule.span_le.mpr fun A hA => hM ⟨A, hA⟩
  have hcomm : ∀ A : ℋ →L[ℂ] ℋ, A * M = M * A := by
    intro A
    exact hspan (by rw [CStarAlgebra.span_unitary]; exact Submodule.mem_top)
  have hcenter : M ∈ Subalgebra.center ℂ (ℋ →L[ℂ] ℋ) := by
    rw [Subalgebra.mem_center_iff]
    exact hcomm
  obtain ⟨c, hc⟩ := (Algebra.IsCentral.mem_center_iff ℂ).mp hcenter
  exact ⟨c, by simpa [Algebra.algebraMap_eq_smul_one] using hc⟩
private theorem integral_eq_smul_one (X : QuantumState.B ℋ) :
    ∫ u : unitary (QuantumState.B ℋ),
      (u : QuantumState.B ℋ) * X * star (u : QuantumState.B ℋ) ∂(haarUnitary ℋ) =
    ((Module.finrank ℂ ℋ : ℂ)⁻¹ * LinearMap.trace ℂ ℋ (X : L ℋ)) •
      (1 : QuantumState.B ℋ) := by
  set Φ := ∫ u : unitary (ℋ →L[ℂ] ℋ),
    (u : ℋ →L[ℂ] ℋ) * X * star (u : ℋ →L[ℂ] ℋ) ∂(haarUnitary ℋ)
  have hΦ_comm : ∀ V : unitary (ℋ →L[ℂ] ℋ),
      (V : ℋ →L[ℂ] ℋ) * Φ = Φ * (V : ℋ →L[ℂ] ℋ) := by
    intro V
    suffices h_conj : (V : ℋ →L[ℂ] ℋ) * Φ * star (V : ℋ →L[ℂ] ℋ) = Φ by
      have hVV : star (V : ℋ →L[ℂ] ℋ) * (V : ℋ →L[ℂ] ℋ) = 1 :=
        (Unitary.mem_iff.mp V.property).1
      calc
        (V : ℋ →L[ℂ] ℋ) * Φ = (V : ℋ →L[ℂ] ℋ) * Φ * 1 := (mul_one _).symm
        _ = (V : ℋ →L[ℂ] ℋ) * Φ *
            (star (V : ℋ →L[ℂ] ℋ) * (V : ℋ →L[ℂ] ℋ)) := by rw [hVV]
        _ = ((V : ℋ →L[ℂ] ℋ) * Φ * star (V : ℋ →L[ℂ] ℋ)) *
            (V : ℋ →L[ℂ] ℋ) := by rw [mul_assoc ((V : ℋ →L[ℂ] ℋ) * Φ)]
        _ = Φ * (V : ℋ →L[ℂ] ℋ) := by rw [h_conj]
    let conjV : (ℋ →L[ℂ] ℋ) →L[ℂ] (ℋ →L[ℂ] ℋ) :=
      { toFun := fun A => (V : ℋ →L[ℂ] ℋ) * A * star (V : ℋ →L[ℂ] ℋ)
        map_add' := fun A B => by rw [mul_add, add_mul]
        map_smul' := fun c A => by rw [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]
        cont := (continuous_const.mul continuous_id).mul continuous_const }
    have h_pull := conjV.integral_comp_comm (integrable_unitaryConj X)
    have hfVu : ∀ u : unitary (ℋ →L[ℂ] ℋ),
        conjV ((u : ℋ →L[ℂ] ℋ) * X * star (u : ℋ →L[ℂ] ℋ)) =
        ((V * u : unitary (ℋ →L[ℂ] ℋ)) : ℋ →L[ℂ] ℋ) * X *
          star ((V * u : unitary (ℋ →L[ℂ] ℋ)) : ℋ →L[ℂ] ℋ) := by
      intro u
      change (V : ℋ →L[ℂ] ℋ) *
        ((u : ℋ →L[ℂ] ℋ) * X * star (u : ℋ →L[ℂ] ℋ)) *
        star (V : ℋ →L[ℂ] ℋ) = _
      simp only [MulMemClass.coe_mul, star_mul, mul_assoc]
    simp_rw [hfVu] at h_pull
    have h_haar := integral_mul_left_eq_self (μ := haarUnitary ℋ)
      (fun u : unitary (ℋ →L[ℂ] ℋ) =>
        (u : ℋ →L[ℂ] ℋ) * X * star (u : ℋ →L[ℂ] ℋ)) V
    exact h_pull.symm.trans h_haar
  obtain ⟨c, hc⟩ := scalar_of_commutes_unitaries Φ hΦ_comm
  have hc_val : c = (Module.finrank ℂ ℋ : ℂ)⁻¹ *
      LinearMap.trace ℂ ℋ (X : L ℋ) := by
    have hd : (Module.finrank ℂ ℋ : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := ℋ)).ne'
    have h1 : LinearMap.trace ℂ ℋ (Φ : L ℋ) =
        c * (Module.finrank ℂ ℋ : ℂ) := by
      rw [hc]
      change LinearMap.trace ℂ ℋ (c • (1 : L ℋ)) =
        c * (Module.finrank ℂ ℋ : ℂ)
      rw [map_smul, LinearMap.trace_one, smul_eq_mul]
    have h2 : LinearMap.trace ℂ ℋ (Φ : L ℋ) =
        LinearMap.trace ℂ ℋ (X : L ℋ) := by
      have h_tr := (traceCLM ℋ).integral_comp_comm (integrable_unitaryConj X)
      have h_cycl : ∀ u : unitary (ℋ →L[ℂ] ℋ),
          traceCLM ℋ ((u : ℋ →L[ℂ] ℋ) * X * star (u : ℋ →L[ℂ] ℋ)) =
          LinearMap.trace ℂ ℋ (X : L ℋ) := by
        intro u
        simp only [traceCLM]
        change LinearMap.trace ℂ ℋ
          ((((u : ℋ →L[ℂ] ℋ) * X * star (u : ℋ →L[ℂ] ℋ) :
            QuantumState.B ℋ) : L ℋ)) = _
        rw [show (((u : ℋ →L[ℂ] ℋ) * X * star (u : ℋ →L[ℂ] ℋ) :
            QuantumState.B ℋ) : L ℋ) =
            ((u : ℋ →L[ℂ] ℋ) : L ℋ) * (X : L ℋ) *
              ((star (u : ℋ →L[ℂ] ℋ) : QuantumState.B ℋ) : L ℋ) from rfl,
          LinearMap.trace_mul_cycle,
          show ((star (u : ℋ →L[ℂ] ℋ) : QuantumState.B ℋ) : L ℋ) *
              ((u : ℋ →L[ℂ] ℋ) : L ℋ) = 1 from
            congrArg ContinuousLinearMap.toLinearMap (Unitary.mem_iff.mp u.property).1,
          one_mul]
      simp_rw [h_cycl] at h_tr
      simp only [integral_const, probReal_univ, one_smul] at h_tr
      exact h_tr.symm
    have h := h1.symm.trans h2
    rw [← h, mul_comm c (Module.finrank ℂ ℋ : ℂ), ← mul_assoc,
      inv_mul_cancel₀ hd, one_mul]
  rw [hc, hc_val]
end Twirl
section TensorInfrastructure
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]
end TensorInfrastructure
section TwirlLeft
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Nontrivial ℋ₁]
end TwirlLeft
section TwirlRight
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Nontrivial ℋ₂]
end TwirlRight
end HaarUnitaryL
end

set_option autoImplicit true
open QuantumState MeasureTheory TensorCFC
open HaarUnitaryCLM
open scoped TensorProduct
open HaarUnitaryL
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace HaarUnitaryL
theorem _root_.solution (X : L ℋ) :
    twirl X = ((Module.finrank ℂ ℋ : ℂ)⁻¹ * Tr X) • (1 : L ℋ) := by
  unfold twirl
  rw [integral_eq_smul_one]
  rfl
end HaarUnitaryL
