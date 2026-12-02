-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.sInf_maxRelSet_eq_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:42:23.564048+00:00
-- url     : https://prove2.me/submissions/e5881f45-7c4c-4c61-9226-6fb2dc69e9e8

import Definitions.hex_c8.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_6f.hex_8a.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Monotonicity
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_f9.hex_96.Thm_SandwichedRenyiRelativeEntropy_bddBelow_maxRelSet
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
section EigenvectorTransport
open QuantumState
end EigenvectorTransport
namespace SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
section MaxRelEntropy
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ] in
/-- `CFC.rpow σ y` as a real continuous-functional-calculus expression. -/
private lemma rpow_eq_cfc_aux {σ : L ℋ} (hσ : 0 ≤ σ) (y : ℝ) :
    CFC.rpow σ y = cfc (fun x : ℝ => x ^ y) σ := by
  rw [CFC.rpow_eq_pow]; exact CFC.rpow_eq_cfc_real hσ
omit [Nontrivial ℋ] in
section
private lemma spectrum_real_finite_lm (σ : L ℋ) : Set.Finite (spectrum ℝ σ) := by
  letI : IsScalarTower ℝ ℂ (L ℋ) :=
    RestrictScalars.isScalarTower ℝ ℂ (L ℋ)
  rw [← spectrum.preimage_algebraMap ℂ (R := ℝ)]
  exact (Module.End.finite_spectrum σ).preimage
    (fun _ _ _ _ h => RCLike.ofReal_injective h)
private lemma rpow_mul_rpow_cfc {σ : L ℋ} (hσ : 0 ≤ σ) (a b : ℝ) :
    CFC.rpow σ a * CFC.rpow σ b = cfc (fun x : ℝ => x ^ a * x ^ b) σ := by
  have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ σ) :=
    fun g => (spectrum_real_finite_lm σ).continuousOn g
  rw [rpow_eq_cfc_aux hσ a, rpow_eq_cfc_aux hσ b]
  exact (cfc_mul _ _ σ (hcont _) (hcont _)).symm
private lemma rpow_mul_rpow_mul_rpow_cfc {σ : L ℋ} (hσ : 0 ≤ σ) (a b c : ℝ) :
    CFC.rpow σ a * CFC.rpow σ b * CFC.rpow σ c
      = cfc (fun x : ℝ => x ^ a * x ^ b * x ^ c) σ := by
  have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ σ) :=
    fun g => (spectrum_real_finite_lm σ).continuousOn g
  rw [rpow_mul_rpow_cfc hσ a b, rpow_eq_cfc_aux hσ c]
  exact (cfc_mul _ _ σ (hcont _) (hcont _)).symm
private lemma rpow_half_sq {σ : L ℋ} (hσ : 0 ≤ σ) :
    CFC.rpow σ (1/2) * CFC.rpow σ (1/2) = σ := by
  rw [rpow_mul_rpow_cfc hσ]
  have hfun : (spectrum ℝ σ).EqOn (fun x : ℝ => x ^ (1/2:ℝ) * x ^ (1/2:ℝ)) (fun x :
    ℝ => x) := by
    intro x hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hσ hx
    change x ^ (1/2:ℝ) * x ^ (1/2:ℝ) = x
    rcases eq_or_lt_of_le hx0 with h0 | hpos
    · rw [← h0, Real.zero_rpow (show (1/2:ℝ) ≠ 0 by norm_num), mul_zero]
    · rw [← Real.rpow_add hpos, show (1/2:ℝ) + 1/2 = 1 by norm_num, Real.rpow_one]
  rw [cfc_congr hfun, cfc_id' ℝ σ]
private lemma rpow_half_mul_rpow_neg_comm {σ : L ℋ} (hσ : 0 ≤ σ) :
    CFC.rpow σ (1/2) * CFC.rpow σ (-(1/2)) = CFC.rpow σ (-(1/2)) * CFC.rpow σ (1/2) := by
  rw [rpow_mul_rpow_cfc hσ, rpow_mul_rpow_cfc hσ]
  exact cfc_congr (fun x _ => mul_comm _ _)
private lemma self_mul_rpow_half_mul_rpow_neg {σ : L ℋ} (hσ : 0 ≤ σ) :
    σ * (CFC.rpow σ (1/2) * CFC.rpow σ (-(1/2))) = σ := by
  rw [← mul_assoc]
  nth_rewrite 1 [show σ = CFC.rpow σ (1:ℝ) from
    (CFC.rpow_one σ hσ).symm]
  rw [rpow_mul_rpow_mul_rpow_cfc hσ]
  have hfun : (spectrum ℝ σ).EqOn
      (fun x : ℝ => x ^ (1:ℝ) * x ^ (1/2:ℝ) * x ^ (-(1/2):ℝ)) (fun x : ℝ => x) := by
    intro x hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hσ hx
    change x ^ (1:ℝ) * x ^ (1/2:ℝ) * x ^ (-(1/2):ℝ) = x
    rcases eq_or_lt_of_le hx0 with h0 | hpos
    · rw [← h0, Real.zero_rpow (show (1:ℝ) ≠ 0 by norm_num),
        Real.zero_rpow (show (1/2:ℝ) ≠ 0 by norm_num),
        Real.zero_rpow (show (-(1/2):ℝ) ≠ 0 by norm_num)]
      ring
    · rw [← Real.rpow_add hpos, ← Real.rpow_add hpos,
        show (1:ℝ) + 1/2 + (-(1/2)) = 1 by norm_num, Real.rpow_one]
  rw [cfc_congr hfun, cfc_id' ℝ σ]
private lemma rpow_neg_conj_self_le_one {σ : L ℋ} (hσ : 0 ≤ σ) :
    CFC.rpow σ (-(1/2)) * σ * CFC.rpow σ (-(1/2)) ≤ 1 := by
  nth_rewrite 2 [show σ = CFC.rpow σ (1:ℝ) from
    (CFC.rpow_one σ hσ).symm]
  rw [rpow_mul_rpow_mul_rpow_cfc hσ]
  apply cfc_le_one
  intro x hx
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hσ hx
  change x ^ (-(1/2):ℝ) * x ^ (1:ℝ) * x ^ (-(1/2):ℝ) ≤ 1
  rcases eq_or_lt_of_le hx0 with h0 | hpos
  · rw [← h0, Real.zero_rpow (show (-(1/2):ℝ) ≠ 0 by norm_num),
      Real.zero_rpow (show (1:ℝ) ≠ 0 by norm_num)]
    norm_num
  · refine le_of_eq ?_
    rw [← Real.rpow_add hpos, ← Real.rpow_add hpos,
      show (-(1/2):ℝ) + 1 + (-(1/2)) = 0 by norm_num, Real.rpow_zero]
end
private lemma conjugate_rpow_self_eq {ρ σ : L ℋ}
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hsupp : SupportLE ρ σ) :
    CFC.rpow σ (1/2) * (CFC.rpow σ (-(1/2)) * ρ * CFC.rpow σ (-(1/2))) * CFC.rpow σ (1/2)
      = ρ := by
  have hsa_s : IsSelfAdjoint (CFC.rpow σ (1/2)) := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have hsa_t : IsSelfAdjoint (CFC.rpow σ (-(1/2))) := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have hcomm := rpow_half_mul_rpow_neg_comm hσ
  have hσP := self_mul_rpow_half_mul_rpow_neg hσ
  -- `P := σ^{1/2} σ^{-1/2}` is self-adjoint.
  have hP_sa : star (CFC.rpow σ (1/2) * CFC.rpow σ (-(1/2)))
      = CFC.rpow σ (1/2) * CFC.rpow σ (-(1/2)) := by
    rw [star_mul, hsa_t.star_eq, hsa_s.star_eq, ← hcomm]
  -- `ρ · P = ρ` (kernel of `σ` is killed by `ρ`).
  have hρP : ρ * (CFC.rpow σ (1/2) * CFC.rpow σ (-(1/2))) = ρ := by
    refine LinearMap.ext fun v => ?_
    have hker : v - (CFC.rpow σ (1/2) * CFC.rpow σ (-(1/2))) v ∈
        LinearMap.ker σ := by
      rw [LinearMap.mem_ker, map_sub]
      change σ v - (σ * (CFC.rpow σ (1/2) * CFC.rpow σ (-(1/2)))) v = 0
      rw [hσP, sub_self]
    have hv0 : ρ (v - (CFC.rpow σ (1/2) * CFC.rpow σ (-(1/2))) v) = 0 :=
      LinearMap.mem_ker.mp (hsupp hker)
    rw [map_sub] at hv0
    change (ρ * (CFC.rpow σ (1/2) * CFC.rpow σ (-(1/2)))) v = ρ v
    exact (sub_eq_zero.mp hv0).symm
  -- `P · ρ = ρ` (adjoint of the previous).
  have hPρ : (CFC.rpow σ (1/2) * CFC.rpow σ (-(1/2))) * ρ = ρ := by
    have h := congrArg star hρP
    rwa [star_mul, hP_sa, (IsSelfAdjoint.of_nonneg hρ).star_eq] at h
  have key : CFC.rpow σ (1/2) * (CFC.rpow σ (-(1/2)) * ρ * CFC.rpow σ (-(1/2))) * CFC.rpow
    σ (1/2)
      = (CFC.rpow σ (1/2) * CFC.rpow σ (-(1/2))) * ρ * (CFC.rpow σ (-(1/2)) * CFC.rpow σ (1/2))
        := by
    simp only [mul_assoc]
  rw [key, ← hcomm, hPρ, hρP]
end MaxRelEntropy
end SandwichedRenyiRelativeEntropy
end

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hsupp : SupportLE ρ σ) :
    sInf (maxRelSet ρ σ) = ‖CFC.rpow σ (-(1/2)) * ρ * CFC.rpow σ (-(1/2))‖ := by
  set M := CFC.rpow σ (-(1/2)) * ρ * CFC.rpow σ (-(1/2)) with hM
  have hMnn : (0 : L ℋ) ≤ M := conjugate_nonneg_of_nonneg hρ CFC.rpow_nonneg
  have hsa_s : IsSelfAdjoint (CFC.rpow σ (1/2)) := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have hsa_t : IsSelfAdjoint (CFC.rpow σ (-(1/2))) := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  -- `‖M‖ ∈ maxRelSet ρ σ`, i.e. `ρ ≤ ‖M‖ • σ`.
  have hmem : ‖M‖ ∈ maxRelSet ρ σ := by
    refine ⟨norm_nonneg _, ?_⟩
    have hMle : M ≤ algebraMap ℝ (L ℋ) ‖M‖ :=
      IsSelfAdjoint.le_algebraMap_norm_self (IsSelfAdjoint.of_nonneg hMnn)
    have hconj := hsa_s.conjugate_le_conjugate hMle
    rw [hM, conjugate_rpow_self_eq hρ hσ hsupp] at hconj
    have hRHS : CFC.rpow σ (1/2) * algebraMap ℝ (L ℋ) ‖M‖ * CFC.rpow σ (1/2)
        = (‖M‖ : ℝ) • σ := by
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, rpow_half_sq hσ]
    rw [hRHS] at hconj
    rw [Complex.coe_smul]; exact hconj
  -- `‖M‖` is a lower bound of `maxRelSet ρ σ`.
  have hlb : ∀ lam ∈ maxRelSet ρ σ, ‖M‖ ≤ lam := by
    intro lam hlam
    have hlam0 : 0 ≤ lam := hlam.1
    have hle : ρ ≤ (lam : ℝ) • σ := by
      have h := hlam.2; rwa [Complex.coe_smul] at h
    have hconj := hsa_t.conjugate_le_conjugate hle
    rw [← hM] at hconj
    have hrhs : CFC.rpow σ (-(1/2)) * ((lam : ℝ) • σ) * CFC.rpow σ (-(1/2))
        = (lam : ℝ) • (CFC.rpow σ (-(1/2)) * σ * CFC.rpow σ (-(1/2))) := by
      rw [mul_smul_comm, smul_mul_assoc]
    rw [hrhs] at hconj
    have hstep : (lam : ℝ) • (CFC.rpow σ (-(1/2)) * σ * CFC.rpow σ (-(1/2)))
        ≤ (lam : ℝ) • (1 : L ℋ) := by
      rw [← sub_nonneg, ← smul_sub]
      exact smul_nonneg hlam0 (sub_nonneg.mpr (rpow_neg_conj_self_le_one hσ))
    have hMle1 : M ≤ algebraMap ℝ (L ℋ) lam := by
      rw [Algebra.algebraMap_eq_smul_one]; exact le_trans hconj hstep
    exact (CStarAlgebra.norm_le_iff_le_algebraMap M hlam0 hMnn).mpr hMle1
  exact le_antisymm (csInf_le (bddBelow_maxRelSet ρ σ) hmem) (le_csInf ⟨‖M‖, hmem⟩ hlb)
end SandwichedRenyiRelativeEntropy
