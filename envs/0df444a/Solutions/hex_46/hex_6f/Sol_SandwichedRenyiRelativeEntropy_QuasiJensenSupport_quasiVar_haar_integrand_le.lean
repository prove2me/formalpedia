-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.QuasiJensenSupport.quasiVar_haar_integrand_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:35:46.167045+00:00
-- url     : https://prove2.me/submissions/85ecc3cf-b421-423f-9994-75e778daa15f

import Definitions.hex_a9.hex_ab.Def_Quantum_QuantumEntropy_HaarTwirl
import Definitions.hex_58.hex_87.Def_Quantum_QuantumEntropy_Common_RpowContinuity
import Definitions.hex_d2.hex_5e.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_Cone
import Definitions.hex_ea.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_ConcavitySupportCore
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_d9.hex_1d.Thm_SandwichedRenyiRelativeEntropy_isUnit_of_pdSetLM
import Theorems.hex_3c.hex_45.Thm_SandwichedRenyiRelativeEntropy_quasiVar_isometric_conj
import Theorems.hex_67.hex_5b.Thm_SandwichedRenyiRelativeEntropy_quasiVar_le_quasi
import Theorems.hex_b3.hex_f8.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_isometric_conj
import Theorems.hex_55.hex_2a.Thm_SandwichedRenyiRelativeEntropy_tensorMap_right_unitary_of_unitary
import Theorems.hex_0c.hex_ab.Thm_TensorCFC_tensorMap_right_star
attribute [local simp] HaarUnitaryCLM.traceOutLeft_toLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutRight_toLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
universe u
open SandwichedRenyiRelativeEntropy.QuasiJensenSupport
attribute [local irreducible] sandwichedQuasi quasiVar
namespace SandwichedRenyiRelativeEntropy.QuasiJensenSupport
theorem _root_.solution
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    {ℋ_env : Type u} [Qudit ℋ_env] [Nontrivial ℋ_env]
    {α : ℝ} (hα_gt : 1 < α)
    {ρ σ : L ℋ} (hρ_nn : (0 : L ℋ) ≤ ρ) (hσ_nn : (0 : L ℋ) ≤ σ)
    (hσ_pd : σ ∈ pdSetLM (ℋ := ℋ))
    (V : ℋ →ₗ[ℂ] (𝒦 ⊗[ℂ] ℋ_env))
    (hV : (LinearMap.adjoint V).comp V = (1 : L ℋ))
    {Hopt : L (𝒦 ⊗[ℂ] ℋ_env)} (hHopt_nn : (0 : L (𝒦 ⊗[ℂ] ℋ_env)) ≤ Hopt)
    (u : unitary (L ℋ_env)) :
    (quasiVar α
        (TensorProduct.map (LinearMap.id (M := 𝒦)) ((u : L ℋ_env)) *
            ((V.comp ρ).comp (LinearMap.adjoint V)) *
          TensorProduct.map (LinearMap.id (M := 𝒦)) (star (u : L ℋ_env)))
        (TensorProduct.map (LinearMap.id (M := 𝒦)) ((u : L ℋ_env)) *
            ((V.comp σ).comp (LinearMap.adjoint V)) *
          TensorProduct.map (LinearMap.id (M := 𝒦)) (star (u : L ℋ_env)))
        Hopt).re ≤
      (sandwichedQuasi α
        (TensorProduct.map (LinearMap.id (M := 𝒦)) ((u : L ℋ_env)) *
            ((V.comp ρ).comp (LinearMap.adjoint V)) *
          TensorProduct.map (LinearMap.id (M := 𝒦)) (star (u : L ℋ_env)))
        (TensorProduct.map (LinearMap.id (M := 𝒦)) ((u : L ℋ_env)) *
            ((V.comp σ).comp (LinearMap.adjoint V)) *
          TensorProduct.map (LinearMap.id (M := 𝒦)) (star (u : L ℋ_env)))).re := by
  have hα0 : (0 : ℝ) < α := by linarith
  have hα_ne1 : α ≠ 1 := ne_of_gt hα_gt
  have hHopt_pos : Hopt.IsPositive := (LinearMap.nonneg_iff_isPositive _).mp hHopt_nn
  set W : L (𝒦 ⊗[ℂ] ℋ_env) := TensorProduct.map (LinearMap.id (M := 𝒦)) ((u : L
    ℋ_env))
    with hW_def
  have hW_unit : W ∈ unitary (L (𝒦 ⊗[ℂ] ℋ_env)) := tensorMap_right_unitary_of_unitary u
  have hadjW : LinearMap.adjoint W =
      TensorProduct.map (LinearMap.id (M := 𝒦)) (star (u : L ℋ_env)) := by
    rw [hW_def, ← LinearMap.star_eq_adjoint, TensorCFC.tensorMap_right_star]
  set Vu : ℋ →ₗ[ℂ] (𝒦 ⊗[ℂ] ℋ_env) := W.comp V with hVu_def
  have hVu_iso : (LinearMap.adjoint Vu).comp Vu = 1 := by
    have hWadjW : LinearMap.adjoint W * W = 1 := by
      have h := (Unitary.mem_iff.mp hW_unit).1
      rwa [LinearMap.star_eq_adjoint] at h
    rw [hVu_def, LinearMap.adjoint_comp]
    calc ((LinearMap.adjoint V).comp (LinearMap.adjoint W)).comp (W.comp V)
        = (LinearMap.adjoint V).comp ((LinearMap.adjoint W * W).comp V) := by
          simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
      _ = (LinearMap.adjoint V).comp V := by
          rw [hWadjW, Module.End.one_eq_id, LinearMap.id_comp]
      _ = 1 := hV
  have hgρu_eq : W * ((V.comp ρ).comp (LinearMap.adjoint V)) *
      TensorProduct.map (LinearMap.id (M := 𝒦)) (star (u : L ℋ_env)) =
      (Vu.comp ρ).comp (LinearMap.adjoint Vu) := by
    rw [hVu_def, LinearMap.adjoint_comp, ← hadjW]
    simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
  have hgσu_eq : W * ((V.comp σ).comp (LinearMap.adjoint V)) *
      TensorProduct.map (LinearMap.id (M := 𝒦)) (star (u : L ℋ_env)) =
      (Vu.comp σ).comp (LinearMap.adjoint Vu) := by
    rw [hVu_def, LinearMap.adjoint_comp, ← hadjW]
    simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
  rw [hgρu_eq, hgσu_eq, quasiVar_isometric_conj Vu hVu_iso hα0 hα_ne1 hσ_nn hHopt_nn,
    sandwichedQuasi_isometric_conj Vu hVu_iso hα0 hα_ne1 hρ_nn hσ_nn]
  exact (RCLike.le_iff_re_im.mp (quasiVar_le_quasi hα_gt
    ((LinearMap.nonneg_iff_isPositive ρ).mp hρ_nn)
    ((LinearMap.nonneg_iff_isPositive σ).mp hσ_nn)
    (hHopt_pos.adjoint_conj Vu) (isUnit_of_pdSetLM hσ_pd))).1
end SandwichedRenyiRelativeEntropy.QuasiJensenSupport
