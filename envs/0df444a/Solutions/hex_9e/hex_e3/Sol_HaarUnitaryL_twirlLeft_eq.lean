-- Prove2me | solution 1 for HaarUnitaryL.twirlLeft_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:56:56.869163+00:00
-- url     : https://prove2.me/submissions/324c79c1-0a49-4159-8c98-d016e6b35b2b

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
private lemma tensorMap_mul (A₁ A₂ : B ℋ₁) (B₁ B₂ : B ℋ₂) :
    tensorMap A₁ B₁ * tensorMap A₂ B₂ = tensorMap (A₁ * A₂) (B₁ * B₂) := by
  change (TensorProduct.map (A₁ : L ℋ₁) (B₁ : L ℋ₂) *
      TensorProduct.map (A₂ : L ℋ₁) (B₂ : L ℋ₂)).toContinuousLinearMap =
    (TensorProduct.map ((A₁ : L ℋ₁) * (A₂ : L ℋ₁))
      ((B₁ : L ℋ₂) * (B₂ : L ℋ₂))).toContinuousLinearMap
  exact congrArg LinearMap.toContinuousLinearMap
    (TensorProduct.map_mul (A₁ : L ℋ₁) (A₂ : L ℋ₁)
      (B₁ : L ℋ₂) (B₂ : L ℋ₂)).symm
private lemma traceOutLeft_tensorMap (A : ℋ₁ →L[ℂ] ℋ₁) (B : ℋ₂ →L[ℂ] ℋ₂) :
    traceOutLeft (tensorMap A B) =
      LinearMap.trace ℂ ℋ₁ (A : L ℋ₁) • B := by
  change (QuantumChannel.traceOutLeft
      (TensorProduct.map (A : L ℋ₁) (B : L ℋ₂))).toContinuousLinearMap =
    (LinearMap.trace ℂ ℋ₁ (A : L ℋ₁) • (B : L ℋ₂)).toContinuousLinearMap
  congr 1
  rw [← QuantumChannel.endomorphismTensorEquiv_symm_tmul (A : L ℋ₁) (B : L ℋ₂),
    QuantumChannel.traceOutLeft_tmul]
private lemma traceOutLeft_add
    (X Y : B (ℋ₁ ⊗[ℂ] ℋ₂)) :
    traceOutLeft (X + Y) = traceOutLeft X + traceOutLeft Y := by
  change (QuantumChannel.traceOutLeft
      ((X : L (ℋ₁ ⊗[ℂ] ℋ₂)) + (Y : L (ℋ₁ ⊗[ℂ] ℋ₂)))).toContinuousLinearMap =
    (QuantumChannel.traceOutLeft (X : L (ℋ₁ ⊗[ℂ] ℋ₂)) +
      QuantumChannel.traceOutLeft (Y : L (ℋ₁ ⊗[ℂ] ℋ₂))).toContinuousLinearMap
  exact congrArg LinearMap.toContinuousLinearMap
    (QuantumChannel.traceOutLeft.map_add
      (X : L (ℋ₁ ⊗[ℂ] ℋ₂)) (Y : L (ℋ₁ ⊗[ℂ] ℋ₂)))
end TensorInfrastructure
section TwirlLeft
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Nontrivial ℋ₁]
private lemma integrable_leftConjugation
    (X : B (ℋ₁ ⊗[ℂ] ℋ₂)) :
    Integrable (fun u : unitary (B ℋ₁) =>
      HaarUnitaryCLM.tensorMap (u : B ℋ₁) (1 : B ℋ₂) * X *
        HaarUnitaryCLM.tensorMap (star (u : B ℋ₁)) (1 : B ℋ₂))
      (haarUnitary ℋ₁) := by
  have hl : Continuous (fun u : unitary (B ℋ₁) =>
      HaarUnitaryCLM.tensorMap (u : B ℋ₁) (1 : B ℋ₂)) :=
    (continuous_tensorMap_left (1 : B ℋ₂)).comp continuous_subtype_val
  have hr : Continuous (fun u : unitary (B ℋ₁) =>
      HaarUnitaryCLM.tensorMap (star (u : B ℋ₁)) (1 : B ℋ₂)) :=
    (continuous_tensorMap_left (1 : B ℋ₂)).comp
      (continuous_star.comp continuous_subtype_val)
  exact ((hl.mul continuous_const).mul hr).integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport _) (Set.subset_univ _))
private theorem integral_left_eq
    (X : (ℋ₁ ⊗[ℂ] ℋ₂) →L[ℂ] (ℋ₁ ⊗[ℂ] ℋ₂)) :
    ∫ u : unitary (ℋ₁ →L[ℂ] ℋ₁),
      tensorMap (u : ℋ₁ →L[ℂ] ℋ₁) (1 : ℋ₂ →L[ℂ] ℋ₂) * X *
        tensorMap (star (u : ℋ₁ →L[ℂ] ℋ₁)) (1 : ℋ₂ →L[ℂ] ℋ₂)
    ∂(haarUnitary ℋ₁) =
    tensorMap ((Module.finrank ℂ ℋ₁ : ℂ)⁻¹ • (1 : ℋ₁ →L[ℂ] ℋ₁))
      (traceOutLeft X) := by
  let e₁ := Module.End.toContinuousLinearMap (𝕜 := ℂ) ℋ₁
  let e₂ := Module.End.toContinuousLinearMap (𝕜 := ℂ) ℋ₂
  let e₁₂ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (ℋ₁ ⊗[ℂ] ℋ₂)
  suffices h : ∀ Y : L ℋ₁ ⊗[ℂ] L ℋ₂,
      (∫ u : unitary (ℋ₁ →L[ℂ] ℋ₁),
        tensorMap (u : ℋ₁ →L[ℂ] ℋ₁) (1 : ℋ₂ →L[ℂ] ℋ₂) *
          e₁₂ ((QuantumChannel.endomorphismTensorEquiv (ℋ₁ := ℋ₁)
            (ℋ₂ := ℋ₂)).symm Y) *
          tensorMap (star (u : ℋ₁ →L[ℂ] ℋ₁)) (1 : ℋ₂ →L[ℂ] ℋ₂)
        ∂(haarUnitary ℋ₁)) =
      tensorMap ((Module.finrank ℂ ℋ₁ : ℂ)⁻¹ • (1 : ℋ₁ →L[ℂ] ℋ₁))
        (traceOutLeft (e₁₂ ((QuantumChannel.endomorphismTensorEquiv (ℋ₁ := ℋ₁)
          (ℋ₂ := ℋ₂)).symm Y))) by
    simpa only [LinearEquiv.symm_apply_apply, e₁₂.apply_symm_apply] using
      h ((QuantumChannel.endomorphismTensorEquiv (ℋ₁ := ℋ₁)
        (ℋ₂ := ℋ₂)) (e₁₂.symm X))
  intro Y
  induction Y using TensorProduct.induction_on with
  | zero =>
      dsimp only [tensorMap, traceOutLeft]
      simp [TensorProduct.map_zero_right]
  | tmul A B =>
      rw [QuantumChannel.endomorphismTensorEquiv_symm_tmul]
      have htm : e₁₂ (TensorProduct.map A B) = tensorMap (e₁ A) (e₂ B) := by
        change e₁₂ (TensorProduct.map A B) =
          e₁₂ (TensorProduct.map (e₁.symm (e₁ A)) (e₂.symm (e₂ B)))
        rw [e₁.symm_apply_apply, e₂.symm_apply_apply]
      rw [htm]
      have hintegrand : ∀ u : unitary (ℋ₁ →L[ℂ] ℋ₁),
          tensorMap (u : ℋ₁ →L[ℂ] ℋ₁) (1 : ℋ₂ →L[ℂ] ℋ₂) *
            tensorMap (e₁ A) (e₂ B) *
            tensorMap (star (u : ℋ₁ →L[ℂ] ℋ₁)) (1 : ℋ₂ →L[ℂ] ℋ₂) =
          tensorMap ((u : ℋ₁ →L[ℂ] ℋ₁) * e₁ A *
            star (u : ℋ₁ →L[ℂ] ℋ₁)) (e₂ B) := by
        intro u
        rw [tensorMap_mul, tensorMap_mul]
        simp only [mul_one, one_mul]
      simp_rw [hintegrand]
      calc
        (∫ u : unitary (ℋ₁ →L[ℂ] ℋ₁),
            tensorMap ((u : ℋ₁ →L[ℂ] ℋ₁) * e₁ A *
              star (u : ℋ₁ →L[ℂ] ℋ₁)) (e₂ B) ∂(haarUnitary ℋ₁)) =
            tensorMapRight (e₂ B)
              (∫ u : unitary (ℋ₁ →L[ℂ] ℋ₁),
                (u : ℋ₁ →L[ℂ] ℋ₁) * e₁ A *
                  star (u : ℋ₁ →L[ℂ] ℋ₁) ∂(haarUnitary ℋ₁)) :=
          (tensorMapRight (e₂ B)).integral_comp_comm (integrable_unitaryConj (e₁ A))
        _ = tensorMap ((Module.finrank ℂ ℋ₁ : ℂ)⁻¹ • (1 : ℋ₁ →L[ℂ] ℋ₁))
              (traceOutLeft (tensorMap (e₁ A) (e₂ B))) := by
          rw [integral_eq_smul_one, traceOutLeft_tensorMap]
          change tensorMap
              (((Module.finrank ℂ ℋ₁ : ℂ)⁻¹ * LinearMap.trace ℂ ℋ₁ A) •
                (1 : ℋ₁ →L[ℂ] ℋ₁)) (e₂ B) =
            tensorMap ((Module.finrank ℂ ℋ₁ : ℂ)⁻¹ •
              (1 : ℋ₁ →L[ℂ] ℋ₁))
              (LinearMap.trace ℂ ℋ₁ A • e₂ B)
          calc
            tensorMap
                (((Module.finrank ℂ ℋ₁ : ℂ)⁻¹ * LinearMap.trace ℂ ℋ₁ A) •
                  (1 : ℋ₁ →L[ℂ] ℋ₁)) (e₂ B) =
                ((Module.finrank ℂ ℋ₁ : ℂ)⁻¹ * LinearMap.trace ℂ ℋ₁ A) •
                  tensorMap (1 : ℋ₁ →L[ℂ] ℋ₁) (e₂ B) :=
              tensorMap_smul_left _ _ _
            _ = LinearMap.trace ℂ ℋ₁ A •
                ((Module.finrank ℂ ℋ₁ : ℂ)⁻¹ •
                  tensorMap (1 : ℋ₁ →L[ℂ] ℋ₁) (e₂ B)) := by
              simp only [smul_smul]
              rw [mul_comm]
            _ = LinearMap.trace ℂ ℋ₁ A •
                tensorMap ((Module.finrank ℂ ℋ₁ : ℂ)⁻¹ •
                  (1 : ℋ₁ →L[ℂ] ℋ₁)) (e₂ B) := by
              rw [tensorMap_smul_left]
            _ = tensorMap ((Module.finrank ℂ ℋ₁ : ℂ)⁻¹ •
                  (1 : ℋ₁ →L[ℂ] ℋ₁))
                (LinearMap.trace ℂ ℋ₁ A • e₂ B) :=
              (tensorMap_smul_right _ _ _).symm
  | add Y₁ Y₂ hY₁ hY₂ =>
      simp only [map_add, mul_add, add_mul]
      rw [integral_add
        (integrable_leftConjugation _)
        (integrable_leftConjugation _),
        hY₁, hY₂, traceOutLeft_add, tensorMap_add_right]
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
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Nontrivial ℋ₁]
namespace HaarUnitaryL
theorem _root_.solution (X : L (ℋ₁ ⊗[ℂ] ℋ₂)) :
    twirlLeft X =
      TensorProduct.map ((Module.finrank ℂ ℋ₁ : ℂ)⁻¹ • (1 : L ℋ₁))
        (QuantumChannel.traceOutLeft X) := by
  unfold twirlLeft
  rw [integral_left_eq]
  rfl
end HaarUnitaryL
