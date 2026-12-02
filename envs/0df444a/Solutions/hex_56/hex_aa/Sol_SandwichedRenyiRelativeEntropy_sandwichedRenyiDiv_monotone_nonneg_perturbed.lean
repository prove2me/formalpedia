-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv_monotone_nonneg_perturbed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:41:36.747922+00:00
-- url     : https://prove2.me/submissions/da194a3c-7d98-412d-b0ad-f36074341889

import Definitions.hex_21.hex_fd.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_ContinuityCore
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Theorems.hex_56.hex_c6.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_re_ne_zero_of_pdSetLM
import Theorems.hex_4b.hex_96.Thm_SandwichedRenyiRelativeEntropy_jensen_haar_core
import Theorems.hex_2a.hex_ef.Thm_SandwichedRenyiRelativeEntropy_maxmixed_pdSetLM
import Theorems.hex_87.hex_09.Thm_SandwichedRenyiRelativeEntropy_nonneg_add_pos_smul_one_pdSetLM
import Theorems.hex_67.hex_a3.Thm_SandwichedRenyiRelativeEntropy_nonneg_of_pdSetLM
import Theorems.hex_52.hex_77.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_add_nonneg
import Theorems.hex_32.hex_22.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_strictPositivity_certificate
import Theorems.hex_86.hex_e4.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_eq_direct
import Theorems.hex_b3.hex_f8.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_isometric_conj
import Theorems.hex_9f.hex_e3.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_self_pdSetLM
import Theorems.hex_b5.hex_bf.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_tensor
import Theorems.hex_11.hex_8e.Thm_SandwichedRenyiRelativeEntropy_trace_re_pos_of_pdSetLM

section
namespace SandwichedRenyiRelativeEntropy
section RepresentationSupport
open QuantumState
open scoped ComplexOrder NNReal Topology
universe uRep
variable {ℋ : Type uRep} [Qudit ℋ]
end RepresentationSupport
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
private lemma sandwichedQuasi_re_nonneg
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    (α : ℝ) (ρ σ : L ℋ) :
    0 ≤ (sandwichedQuasi α ρ σ).re := by
  have hpos : (0 : L ℋ) ≤ CFC.rpow
      (CFC.rpow σ ((1 - α) / (2 * α)) * ρ *
        CFC.rpow σ ((1 - α) / (2 * α))) α := CFC.rpow_nonneg
  have h := ((LinearMap.nonneg_iff_isPositive _).mp hpos).trace_nonneg
  rw [Complex.le_def] at h
  rw [sandwichedQuasi_eq_direct]
  exact h.1
private theorem sandwichedQuasi_jensen_haar_local
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    {ℋ_env : Type u} [Qudit ℋ_env] [Nontrivial ℋ_env]
    {α : ℝ} (hα_ge : (1 : ℝ) / 2 ≤ α) (hα_ne1 : α ≠ 1)
    {ρ σ : L ℋ}
    (hρ : ρ ∈ pdSetLM (ℋ := ℋ)) (hσ : σ ∈ pdSetLM (ℋ := ℋ))
    (V : ℋ →ₗ[ℂ] (𝒦 ⊗[ℂ] ℋ_env))
    (hV : (LinearMap.adjoint V).comp V = (1 : L ℋ))
    (hEρ : traceOutRight ((V.comp ρ).comp (LinearMap.adjoint V)) ∈ pdSetLM (ℋ := 𝒦))
    (hEσ : traceOutRight ((V.comp σ).comp (LinearMap.adjoint V)) ∈ pdSetLM (ℋ := 𝒦)) :
    ((sandwichedQuasi α
        (traceOutRight ((V.comp ρ).comp (LinearMap.adjoint V)))
        (traceOutRight ((V.comp σ).comp (LinearMap.adjoint V)))).re -
      (sandwichedQuasi α ρ σ).re) * (α - 1) ≤ 0 := by
  have hα0 : 0 < α := by linarith
  have hα_ne0 : α ≠ 0 := ne_of_gt hα0
  set Eρ : L 𝒦 := traceOutRight ((V.comp ρ).comp (LinearMap.adjoint V)) with hEρ_def
  set Eσ : L 𝒦 := traceOutRight ((V.comp σ).comp (LinearMap.adjoint V)) with hEσ_def
  set τ_max : L ℋ_env := (Module.finrank ℂ ℋ_env : ℂ)⁻¹ • (1 : L ℋ_env) with
    hτ_max_def
  have hτ_max_pd : τ_max ∈ pdSetLM (ℋ := ℋ_env) := maxmixed_pdSetLM ℋ_env
  have hτ_max_trace : Tr τ_max = 1 := by
    rw [hτ_max_def, map_smul, smul_eq_mul, LinearMap.trace_one]
    have hd : (Module.finrank ℂ ℋ_env : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := ℋ_env)).ne'
    field_simp
  have hLHS_factor : sandwichedQuasi α
      (TensorProduct.map Eρ τ_max : L (𝒦 ⊗[ℂ] ℋ_env))
      (TensorProduct.map Eσ τ_max) = sandwichedQuasi α Eρ Eσ := by
    rw [sandwichedQuasi_tensor α Eρ Eσ τ_max τ_max
        (nonneg_of_pdSetLM hEρ) (nonneg_of_pdSetLM hEσ)
        (nonneg_of_pdSetLM hτ_max_pd) (nonneg_of_pdSetLM hτ_max_pd),
      sandwichedQuasi_self_pdSetLM hα_ne0 hτ_max_pd, hτ_max_trace, mul_one]
  have hRHS_factor : sandwichedQuasi α
      ((V.comp ρ).comp (LinearMap.adjoint V))
      ((V.comp σ).comp (LinearMap.adjoint V)) = sandwichedQuasi α ρ σ :=
    sandwichedQuasi_isometric_conj V hV hα0 hα_ne1
      (nonneg_of_pdSetLM hρ) (nonneg_of_pdSetLM hσ)
  have h_core := jensen_haar_core hα_ge hα_ne1 hρ hσ V hV hEρ hEσ
  change ((sandwichedQuasi α Eρ Eσ).re - (sandwichedQuasi α ρ σ).re) * (α - 1) ≤ 0
  have hLHS_re : (sandwichedQuasi α
      (TensorProduct.map Eρ τ_max : L (𝒦 ⊗[ℂ] ℋ_env))
      (TensorProduct.map Eσ τ_max)).re = (sandwichedQuasi α Eρ Eσ).re := by
    rw [hLHS_factor]
  have hRHS_re : (sandwichedQuasi α
      ((V.comp ρ).comp (LinearMap.adjoint V))
      ((V.comp σ).comp (LinearMap.adjoint V))).re = (sandwichedQuasi α ρ σ).re := by
    rw [hRHS_factor]
  rw [← hLHS_re, ← hRHS_re]
  exact h_core
private theorem sandwichedRenyiDiv_monotone_pd
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦)
    {α : ℝ} (hα_ge : (1 : ℝ) / 2 ≤ α) (hα_ne1 : α ≠ 1)
    {ρ σ : L ℋ}
    (hρ : ρ ∈ pdSetLM (ℋ := ℋ)) (hσ : σ ∈ pdSetLM (ℋ := ℋ))
    (hΦρ : Φ.toFun ρ ∈ pdSetLM (ℋ := 𝒦))
    (hΦσ : Φ.toFun σ ∈ pdSetLM (ℋ := 𝒦)) :
    sandwichedRenyiDiv α (Φ.toFun ρ) (Φ.toFun σ) ≤
      sandwichedRenyiDiv α ρ σ := by
  have hα0 : 0 < α := by linarith
  obtain ⟨ℋ_env, h_qudit, h_nontriv, V, hV_iso, hV_eq⟩ :=
    Φ.exists_isometric_stinespring_dilation
  letI := h_qudit
  letI := h_nontriv
  have hΦρ_eq : Φ.toFun ρ =
      traceOutRight ((V.comp ρ).comp (LinearMap.adjoint V)) := hV_eq ρ
  have hΦσ_eq : Φ.toFun σ =
      traceOutRight ((V.comp σ).comp (LinearMap.adjoint V)) := hV_eq σ
  have hQ_ineq :
      ((sandwichedQuasi α (Φ.toFun ρ) (Φ.toFun σ)).re -
        (sandwichedQuasi α ρ σ).re) * (α - 1) ≤ 0 := by
    have h := sandwichedQuasi_jensen_haar_local hα_ge hα_ne1 hρ hσ V hV_iso
      (hΦρ_eq ▸ hΦρ) (hΦσ_eq ▸ hΦσ)
    rw [hΦρ_eq, hΦσ_eq]
    exact h
  have hTr_Φρ : (Tr (Φ.toFun ρ)).re = (Tr ρ).re := by
    exact congrArg Complex.re (Φ.trace_map ρ).symm
  have hTr_ρ_pos : (0 : ℝ) < (Tr ρ).re := trace_re_pos_of_pdSetLM hρ
  have hQρσ_pos : (0 : ℝ) < (sandwichedQuasi α ρ σ).re := by
    have hn := sandwichedQuasi_re_ne_zero_of_pdSetLM hα0 hρ hσ
    exact lt_of_le_of_ne (sandwichedQuasi_re_nonneg α ρ σ) (Ne.symm hn)
  have hQΦρΦσ_pos :
      (0 : ℝ) < (sandwichedQuasi α (Φ.toFun ρ) (Φ.toFun σ)).re :=
    lt_of_le_of_ne (sandwichedQuasi_re_nonneg α (Φ.toFun ρ) (Φ.toFun σ))
      (Ne.symm (sandwichedQuasi_re_ne_zero_of_pdSetLM hα0 hΦρ hΦσ))
  have hlegacy : sandwichedRenyiDiv α (Φ.toFun ρ) (Φ.toFun σ) ≤
      sandwichedRenyiDiv α ρ σ := by
    unfold sandwichedRenyiDiv
    rw [hTr_Φρ]
    rcases lt_or_gt_of_ne hα_ne1 with hα_lt | hα_gt
    · have hQ_ge : (sandwichedQuasi α ρ σ).re ≤
          (sandwichedQuasi α (Φ.toFun ρ) (Φ.toFun σ)).re := by
        nlinarith
      have hlog := Real.log_le_log (div_pos hQρσ_pos hTr_ρ_pos)
        (div_le_div_of_nonneg_right hQ_ge hTr_ρ_pos.le)
      have hinv : (1 / (α - 1) : ℝ) < 0 := one_div_neg.mpr (by linarith)
      nlinarith
    · have hQ_le : (sandwichedQuasi α (Φ.toFun ρ) (Φ.toFun σ)).re ≤
          (sandwichedQuasi α ρ σ).re := by
        nlinarith
      have hlog := Real.log_le_log (div_pos hQΦρΦσ_pos hTr_ρ_pos)
        (div_le_div_of_nonneg_right hQ_le hTr_ρ_pos.le)
      exact mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr (by linarith))
  exact hlegacy
private theorem sandwichedRenyiDiv_monotone_nonneg_perturbed_aux
    {ℋ 𝒦 : Type u} [Qudit ℋ] [Nontrivial ℋ] [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦)
    {α : ℝ} (hα_ge : (1 : ℝ) / 2 ≤ α) (hα_ne1 : α ≠ 1)
    {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hΦI : Φ.toFun (1 : L ℋ) ∈ pdSetLM (ℋ := 𝒦))
    {ε : ℝ} (hε : 0 < ε) :
    sandwichedRenyiDiv α
        (Φ.toFun (ρ + (ε : ℂ) • 1) : L 𝒦)
        (Φ.toFun (σ + (ε : ℂ) • 1) : L 𝒦) ≤
      sandwichedRenyiDiv α (ρ + (ε : ℂ) • 1)
        (σ + (ε : ℂ) • 1) := by
  have hpd : ∀ {X : L ℋ}, 0 ≤ X → X + (ε : ℂ) • 1 ∈ pdSetLM (ℋ := ℋ) := by
    intro X hX
    exact nonneg_add_pos_smul_one_pdSetLM hX hε
  have hΦpd : ∀ {X : L ℋ}, 0 ≤ X →
      Φ.toFun (X + (ε : ℂ) • 1) ∈ pdSetLM (ℋ := 𝒦) := by
    intro X hX
    change Φ.toLinearMap (X + (ε : ℂ) • 1) ∈ pdSetLM (ℋ := 𝒦)
    rw [map_add, map_smul]
    apply pdSetLM_add_nonneg (map_nonneg Φ.toCompletelyPositiveMap hX)
    apply (pdSetLM_strictPositivity_certificate _).2
    exact IsStrictlyPositive.smul (RCLike.ofReal_pos.mpr hε)
      ((pdSetLM_strictPositivity_certificate _).1 hΦI)
  exact sandwichedRenyiDiv_monotone_pd Φ hα_ge hα_ne1
    (hpd hρ) (hpd hσ) (hΦpd hρ) (hΦpd hσ)
end SandwichedRenyiRelativeEntropy
end

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦)
    {α : ℝ} (hα_ge : (1 : ℝ) / 2 ≤ α) (hα_ne1 : α ≠ 1)
    {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hΦI : Φ.toFun (1 : L ℋ) ∈ pdSetLM (ℋ := 𝒦))
    {ε : ℝ} (hε : 0 < ε) :
    sandwichedRenyiDiv α (Φ.toFun (ρ + (ε : ℂ) • 1) : L 𝒦)
        (Φ.toFun (σ + (ε : ℂ) • 1) : L 𝒦) ≤
      sandwichedRenyiDiv α (ρ + (ε : ℂ) • 1)
        (σ + (ε : ℂ) • 1) :=
  sandwichedRenyiDiv_monotone_nonneg_perturbed_aux Φ hα_ge hα_ne1 hρ hσ hΦI hε
end SandwichedRenyiRelativeEntropy
