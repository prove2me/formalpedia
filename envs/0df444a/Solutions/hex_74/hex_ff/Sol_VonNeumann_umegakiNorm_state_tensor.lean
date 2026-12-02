-- Prove2me | solution 1 for VonNeumann.umegakiNorm_state_tensor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T03:53:55.214545+00:00
-- url     : https://prove2.me/submissions/1d14a647-ad69-4425-a7bf-fad442eeaf81

import Definitions.hex_94.hex_46.Def_Quantum_QuantumEntropy_VonNeumann_Basic
import Definitions.hex_6d.hex_e5.Def_Quantum_QuantumEntropy_VonNeumann_TensorLog
import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_85.hex_b4.Def_Quantum_QuantumEntropy_VonNeumann_StateTensor
import Theorems.hex_1e.hex_fe.Thm_VonNeumann_traceOutLeft_map
import Theorems.hex_b3.hex_8a.Thm_VonNeumann_traceOutRight_map
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_2b.hex_40.Thm_SandwichedRenyiRelativeEntropy_umegakiNorm_eq_toContinuousLinearMap
import Theorems.hex_a8.hex_27.Thm_TensorCFC_log_tensorProduct
import Theorems.hex_46.hex_a9.Thm_VonNeumann_vonNeumannEntropy_def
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
namespace VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
universe u v
section LinearMapCarrier
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
private lemma trace_comp_map_id (Z : L (ℋ₁ ⊗[ℂ] ℋ₂)) (X : L ℋ₁) :
    Tr (Z ∘ₗ TensorProduct.map X (LinearMap.id (M := ℋ₂))) =
      Tr (QuantumChannel.traceOutRight (ℋ₂ := ℋ₁) (ℋ₃ := ℋ₂) Z ∘ₗ X) := by
  obtain ⟨W, rfl⟩ :=
    (endomorphismTensorEquiv (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂)).symm.surjective Z
  induction W using TensorProduct.induction_on with
  | zero => simp
  | tmul P Q =>
      rw [endomorphismTensorEquiv_symm_tmul, ← TensorProduct.map_comp, LinearMap.comp_id,
        LinearMap.trace_tensorProduct', traceOutRight_map, LinearMap.smul_comp,
        map_smul, smul_eq_mul]
      ring
  | add W₁ W₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_comp, map_add, h₁, h₂, map_add, LinearMap.add_comp,
        map_add]
private lemma trace_comp_id_map (Z : L (ℋ₁ ⊗[ℂ] ℋ₂)) (Y : L ℋ₂) :
    Tr (Z ∘ₗ TensorProduct.map (LinearMap.id (M := ℋ₁)) Y) =
      Tr (QuantumChannel.traceOutLeft (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) Z ∘ₗ Y) := by
  obtain ⟨W, rfl⟩ :=
    (endomorphismTensorEquiv (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂)).symm.surjective Z
  induction W using TensorProduct.induction_on with
  | zero => simp
  | tmul P Q =>
      rw [endomorphismTensorEquiv_symm_tmul, ← TensorProduct.map_comp, LinearMap.comp_id,
        LinearMap.trace_tensorProduct', traceOutLeft_map, LinearMap.smul_comp,
        map_smul, smul_eq_mul]
  | add W₁ W₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_comp, map_add, h₁, h₂, map_add, LinearMap.add_comp,
        map_add]
end LinearMapCarrier
section LinearMapEntropy
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]
variable [Nontrivial ℋ₁] [Nontrivial ℋ₂]
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂] in
/-- Partial-trace duality (right):
`Tr(ρ · (X ⊗ 1)) = Tr(Tr₂(ρ) · X)`. -/
private lemma trace_mul_tensorMap_one (ρ : L (ℋ₁ ⊗[ℂ] ℋ₂)) (X : L ℋ₁) :
    Tr (ρ * TensorProduct.map X 1) =
      Tr (QuantumChannel.traceOutRight ρ * X) := by
  exact trace_comp_map_id ρ X
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂] in
/-- Partial-trace duality (left):
`Tr(ρ · (1 ⊗ Y)) = Tr(Tr₁(ρ) · Y)`. -/
private lemma trace_mul_one_tensorMap (ρ : L (ℋ₁ ⊗[ℂ] ℋ₂)) (Y : L ℋ₂) :
    Tr (ρ * TensorProduct.map 1 Y) =
      Tr (QuantumChannel.traceOutLeft ρ * Y) := by
  exact trace_comp_id_map ρ Y
private lemma log_tensorMap (σ₁ : L ℋ₁) (σ₂ : L ℋ₂)
    (hσ₁ : σ₁ ∈ pdSetLM) (hσ₂ : σ₂ ∈ pdSetLM) :
    CFC.log (TensorProduct.map (σ₁.toContinuousLinearMap : L ℋ₁)
        (σ₂.toContinuousLinearMap : L ℋ₂)).toContinuousLinearMap =
      (TensorProduct.map ((CFC.log σ₁.toContinuousLinearMap : B ℋ₁) : L ℋ₁)
          1).toContinuousLinearMap +
        (TensorProduct.map 1
          ((CFC.log σ₂.toContinuousLinearMap : B ℋ₂) : L ℋ₂)).toContinuousLinearMap := by
  change σ₁.toContinuousLinearMap ∈ pdSet at hσ₁
  change σ₂.toContinuousLinearMap ∈ pdSet at hσ₂
  exact TensorCFC.log_tensorProduct (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂)
    σ₁.toContinuousLinearMap σ₂.toContinuousLinearMap hσ₁ hσ₂
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂] in
/-- Taking the trace commutes with returning the lifted CFC product to `L`. -/
private lemma trace_mul_log_toContinuousLinearMap (A : L ℋ₁) :
    Tr (A * ((CFC.log A.toContinuousLinearMap : B ℋ₁) : L ℋ₁)) =
      Tr (((A.toContinuousLinearMap * CFC.log A.toContinuousLinearMap : B ℋ₁) :
        L ℋ₁)) := by
  congr 1
end LinearMapEntropy
end VonNeumann
end

set_option autoImplicit true
open VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
universe u v
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]
variable [Nontrivial ℋ₁] [Nontrivial ℋ₂]
namespace VonNeumann
theorem _root_.solution (ρ : L (ℋ₁ ⊗[ℂ] ℋ₂)) (σ₁ : L ℋ₁) (σ₂ : L ℋ₂)
    (hσ₁ : σ₁ ∈ pdSetLM) (hσ₂ : σ₂ ∈ pdSetLM)
    (hTr : Tr ρ = 1) :
    umegakiNorm ρ (TensorProduct.map σ₁ σ₂) =
      -vonNeumannEntropy ρ
        - (Tr (QuantumChannel.traceOutRight ρ *
          ((CFC.log σ₁.toContinuousLinearMap : B ℋ₁) : L ℋ₁))).re
        - (Tr (QuantumChannel.traceOutLeft ρ *
          ((CFC.log σ₂.toContinuousLinearMap : B ℋ₂) : L ℋ₂))).re := by
  rw [SandwichedRenyiRelativeEntropy.umegakiNorm_eq_toContinuousLinearMap]
  have hσ₁_lm : (σ₁.toContinuousLinearMap : L ℋ₁) = σ₁ := by
    ext x
    rfl
  have hσ₂_lm : (σ₂.toContinuousLinearMap : L ℋ₂) = σ₂ := by
    ext x
    rfl
  have hmap : (TensorProduct.map σ₁ σ₂).toContinuousLinearMap =
      (TensorProduct.map (σ₁.toContinuousLinearMap : L ℋ₁)
        (σ₂.toContinuousLinearMap : L ℋ₂)).toContinuousLinearMap := by
    rw [hσ₁_lm, hσ₂_lm]
  rw [hTr, Complex.one_re, div_one, hmap,
    log_tensorMap σ₁ σ₂ hσ₁ hσ₂]
  rw [mul_sub, mul_add]
  rw [show ((ρ.toContinuousLinearMap * CFC.log ρ.toContinuousLinearMap -
        (ρ.toContinuousLinearMap *
            (TensorProduct.map ((CFC.log σ₁.toContinuousLinearMap : B ℋ₁) : L ℋ₁)
              1).toContinuousLinearMap +
          ρ.toContinuousLinearMap *
            (TensorProduct.map 1
              ((CFC.log σ₂.toContinuousLinearMap : B ℋ₂) : L ℋ₂)).toContinuousLinearMap) :
        B (ℋ₁ ⊗[ℂ] ℋ₂)) : L (ℋ₁ ⊗[ℂ] ℋ₂)) =
      (ρ * ((CFC.log ρ.toContinuousLinearMap : B (ℋ₁ ⊗[ℂ] ℋ₂)) :
          L (ℋ₁ ⊗[ℂ] ℋ₂))) -
        (ρ * TensorProduct.map ((CFC.log σ₁.toContinuousLinearMap : B ℋ₁) : L ℋ₁) 1 +
          ρ * TensorProduct.map 1
            ((CFC.log σ₂.toContinuousLinearMap : B ℋ₂) : L ℋ₂)) from by
      ext x
      rfl]
  rw [map_sub, map_add, Complex.sub_re, Complex.add_re]
  rw [trace_mul_tensorMap_one ρ
      ((CFC.log σ₁.toContinuousLinearMap : B ℋ₁) : L ℋ₁),
    trace_mul_one_tensorMap ρ
      ((CFC.log σ₂.toContinuousLinearMap : B ℋ₂) : L ℋ₂)]
  rw [vonNeumannEntropy_def]
  rw [trace_mul_log_toContinuousLinearMap ρ]
  ring
end VonNeumann
