-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.quasi_re_ne_zero_of_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:48:07.6833+00:00
-- url     : https://prove2.me/submissions/6b641c1a-2f24-466f-b6dd-5f63abd5803a

import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Theorems.hex_b3.hex_f8.Thm_CFCTransport_cfc_rpow_toCLM
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_6a.hex_db.Thm_QuantumChannel_nonneg_apply_eq_zero_of_inner_self_eq_zero
import Theorems.hex_1e.hex_15.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_re_eq_zero_iff
import Theorems.hex_7c.hex_8d.Thm_TensorCFC_mem_spectrum_real_of_eigenvector
import Theorems.hex_4a.hex_17.Thm_TensorCFC_rpow_apply_eigenvector_linear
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
private lemma rpow_apply_eigenvector_clm_support {ℋ : Type*} [Qudit ℋ]
    (T : B ℋ) (hT : 0 ≤ T) (p : ℝ) (v : ℋ) (μ : ℝ)
    (hv : T v = (algebraMap ℝ ℂ μ) • v) (hμ : μ ∈ spectrum ℝ T) :
    CFC.rpow T p v = (algebraMap ℝ ℂ (μ ^ p)) • v := by
  letI : IsScalarTower ℝ ℂ (B ℋ) := RestrictScalars.isScalarTower ℝ ℂ (B ℋ)
  letI : IsScalarTower ℝ ℂ (L ℋ) := RestrictScalars.isScalarTower ℝ ℂ (L ℋ)
  have hμL : μ ∈ spectrum ℝ (T : L ℋ) := by
    rw [← spectrum.preimage_algebraMap ℂ (R := ℝ)] at hμ ⊢
    simpa only [ContinuousLinearMap.spectrum_eq] using hμ
  have hp := congrArg (fun A : B ℋ => A v)
    (CFCTransport.cfc_rpow_toCLM (T : L ℋ) p)
  change CFC.rpow (T : L ℋ) p v = CFC.rpow T p v at hp
  rw [← hp]
  exact TensorCFC.rpow_apply_eigenvector_linear (T : L ℋ)
    ((ContinuousLinearMap.coe_le_coe_iff _ _).mpr hT) p v μ hv hμL
end EigenvectorTransport
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
namespace SandwichedRenyiRelativeEntropy
namespace AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
end AlphaOneSupport
end SandwichedRenyiRelativeEntropy
end

set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {ρ σ : L H} (hρ : 0 ≤ ρ) (hρ0 : ρ ≠ 0)
    (hσ : 0 ≤ σ) (hsupp : SupportLE ρ σ) {α : ℝ} (hα : 0 < α) :
    (sandwichedQuasi α ρ σ).re ≠ 0 := by
  intro hz
  have hzero := (sandwichedQuasi_re_eq_zero_iff hα hρ).mp hz
  let β : ℝ := (1 - α) / (2 * α)
  let P : L H := CFC.rpow σ β
  have hP : P.IsSymmetric :=
    ((LinearMap.nonneg_iff_isPositive P).mp CFC.rpow_nonneg).isSymmetric
  have hpos := (LinearMap.nonneg_iff_isPositive σ).mp hσ
  let b := hpos.isSymmetric.eigenvectorBasis rfl
  let eig := hpos.isSymmetric.eigenvalues rfl
  have heig (i) : σ (b i) = (eig i : ℂ) • b i :=
    hpos.isSymmetric.apply_eigenvectorBasis rfl i
  have hpow (i) : P (b i) = ((eig i ^ β : ℝ) : ℂ) • b i := by
    change (CFC.rpow σ β).toContinuousLinearMap (b i) = _
    rw [CFCTransport.cfc_rpow_toCLM]
    exact rpow_apply_eigenvector_clm_support σ.toContinuousLinearMap hσ β (b i) (eig i)
      (heig i) (TensorCFC.mem_spectrum_real_of_eigenvector
        (b.orthonormal.ne_zero i) (heig i))
  have hkill (i) : ρ (b i) = 0 := by
    by_cases hi : eig i = 0
    · apply hsupp
      change σ (b i) = 0
      simp [heig i, hi]
    · have hp : 0 < eig i := lt_of_le_of_ne
        (hpos.nonneg_eigenvalues rfl i) (Ne.symm hi)
      have hPP : P (ρ (P (b i))) = 0 :=
        congrArg (fun A : L H => A (b i)) hzero
      have hin : RCLike.re (inner ℂ (ρ (P (b i))) (P (b i))) = 0 := by
        rw [← hP, hPP, inner_zero_left]
        rfl
      have hk := QuantumChannel.nonneg_apply_eq_zero_of_inner_self_eq_zero hρ hin
      rw [hpow, map_smul] at hk
      exact (smul_eq_zero.mp hk).resolve_left
        (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos hp β)))
  apply hρ0
  ext x
  rw [LinearMap.zero_apply, ← b.sum_repr x, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hkill, smul_zero]
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
