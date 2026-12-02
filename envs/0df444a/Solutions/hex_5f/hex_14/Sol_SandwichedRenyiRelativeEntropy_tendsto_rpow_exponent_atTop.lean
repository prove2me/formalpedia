-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.tendsto_rpow_exponent_atTop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:42:24.026501+00:00
-- url     : https://prove2.me/submissions/5f842c18-c321-4f1e-a26d-aaf2067ee2e2

import Definitions.hex_c8.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_6f.hex_8a.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Monotonicity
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
import Theorems.hex_4b.hex_77.Thm_QuantumChannel_continuousLinearMap_eq_sum_outer_product
import Theorems.hex_0c.hex_29.Thm_QuantumChannel_continuous_outerL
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
namespace SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
section MaxRelEntropy
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ] in
section
end
private lemma tendsto_rpow_exponent_atTop_clm {σ : B ℋ} (hσ : 0 ≤ σ) :
    Filter.Tendsto (fun α : ℝ => CFC.rpow σ ((1 - α) / (2 * α))) Filter.atTop
      (nhds (CFC.rpow σ (-(1/2)))) := by
  classical
  set n := Module.finrank ℂ ℋ with hn_def
  have hn : Module.finrank ℂ ℋ = n := rfl
  have hσ_pos : σ.IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive σ).mp hσ
  have hσ_sym : σ.IsSymmetric := hσ_pos.isSymmetric
  set b := hσ_sym.eigenvectorBasis hn with hb
  set eig := hσ_sym.eigenvalues hn with heig
  have h_eig_nn : ∀ i, 0 ≤ eig i := fun i => hσ_pos.toLinearMap.nonneg_eigenvalues hn i
  have h_eig_apply : ∀ i, σ (b i) = ((eig i : ℝ) : ℂ) • b i :=
    hσ_sym.apply_eigenvectorBasis hn
  have hb_ne : ∀ i, b i ≠ 0 := fun i => b.orthonormal.ne_zero i
  have hspec : ∀ i, eig i ∈ spectrum ℝ σ :=
    fun i => TensorCFC.mem_spectrum_real_of_eigenvector (hb_ne i) (h_eig_apply i)
  have hβ : Filter.Tendsto (fun α : ℝ => (1 - α) / (2 * α)) Filter.atTop (𝓝 (-(1/2))) := by
    have heq : (fun α : ℝ => (1 - α) / (2 * α)) =ᶠ[Filter.atTop] (fun α => 1 / (2 * α)
      - 1/2) := by
      filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with α hα
      have hαne : α ≠ 0 := ne_of_gt hα
      field_simp
    rw [Filter.tendsto_congr' heq]
    have h2α : Filter.Tendsto (fun α : ℝ => 2 * α) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id
    have h0 : Filter.Tendsto (fun α : ℝ => 1 / (2 * α)) Filter.atTop (𝓝 0) :=
      Filter.Tendsto.div_atTop tendsto_const_nhds h2α
    simpa using h0.sub_const (1/2)
  have key : ∀ i, Filter.Tendsto (fun α : ℝ => CFC.rpow σ ((1 - α) / (2 * α)) (b i))
    Filter.atTop
      (𝓝 (CFC.rpow σ (-(1/2)) (b i))) := by
    intro i
    have hrw : ∀ s : ℝ, CFC.rpow σ s (b i) = (((eig i) ^ s : ℝ) : ℂ) • b i :=
      fun s => rpow_apply_eigenvector_clm_support σ hσ s (b i) (eig i)
        (h_eig_apply i) (hspec i)
    simp only [hrw]
    apply Filter.Tendsto.smul_const
    apply (Complex.continuous_ofReal.tendsto _).comp
    rcases eq_or_lt_of_le (h_eig_nn i) with h0 | hpos
    · rw [← h0, Real.zero_rpow (show (-(1/2):ℝ) ≠ 0 by norm_num)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1:ℝ)] with α hα
      have hne : (1 - α) / (2 * α) ≠ 0 :=
        ne_of_lt (div_neg_of_neg_of_pos (by linarith) (by positivity))
      rw [Real.zero_rpow hne]
    · exact ((Real.continuous_const_rpow (ne_of_gt hpos)).tendsto _).comp hβ
  have hrecon : CFC.rpow σ (-(1/2)) =
      ∑ i, (outer_product (b i) (CFC.rpow σ (-(1/2)) (b i))).toContinuousLinearMap :=
    QuantumChannel.continuousLinearMap_eq_sum_outer_product b _
  have hfun : (fun α : ℝ => CFC.rpow σ ((1 - α) / (2 * α)))
      = (fun α => ∑ i, (outer_product (b i)
        (CFC.rpow σ ((1 - α) / (2 * α)) (b i))).toContinuousLinearMap) :=
    funext fun α => QuantumChannel.continuousLinearMap_eq_sum_outer_product b _
  rw [hrecon, hfun]
  apply tendsto_finset_sum
  intro i _
  exact ((QuantumChannel.continuous_outerL (b i)).tendsto _).comp (key i)
omit [Nontrivial ℋ] in
private lemma main_rpow_toContinuousLinearMap (A : L ℋ) (p : ℝ) :
    (CFC.rpow A p).toContinuousLinearMap = CFC.rpow A.toContinuousLinearMap p := by
  let e : L ℋ ≃⋆ₐ[ℂ] B ℋ :=
    { LinearMap.toContinuousLinearMap with
      map_mul' := fun _ _ => rfl
      map_star' := fun A => by
        rw [LinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
        exact LinearMap.adjoint_toContinuousLinearMap A }
  letI : IsScalarTower ℝ≥0 ℂ (L ℋ) :=
    ⟨fun r c x => by
      change ((r : ℂ) * c) • x = (r : ℂ) • c • x
      rw [mul_smul]⟩
  letI : IsScalarTower ℝ≥0 ℂ (B ℋ) :=
    ⟨fun r c x => by
      change ((r : ℂ) * c) • x = (r : ℂ) • c • x
      rw [mul_smul]⟩
  let eNN : L ℋ ≃ₐ[ℝ≥0] B ℋ := e.toAlgEquiv.restrictScalars ℝ≥0
  change e (cfc (fun x : ℝ≥0 => x ^ p) A) = cfc (fun x : ℝ≥0 => x ^ p) (e A)
  by_cases hA : 0 ≤ A
  · have heA : (0 : B ℋ) ≤ e A := by
      exact (ContinuousLinearMap.coe_le_coe_iff
        (0 : B ℋ) A.toContinuousLinearMap).mp hA
    by_cases hf : ContinuousOn (fun x : ℝ≥0 => x ^ p) (spectrum ℝ≥0 A)
    · exact StarAlgHomClass.map_cfc (R := ℝ≥0) (S := ℂ) e _ A hf
        (StarAlgEquiv.isometry e).continuous hA heA
    · have hf' : ¬ ContinuousOn (fun x : ℝ≥0 => x ^ p)
          (spectrum ℝ≥0 (e A)) := by
        rw [show e A = eNN A from rfl, AlgEquiv.spectrum_eq eNN A]
        exact hf
      rw [cfc_apply_of_not_continuousOn A hf,
        cfc_apply_of_not_continuousOn (e A) hf', map_zero]
  · have heA : ¬ (0 : B ℋ) ≤ e A := by
      intro heA
      exact hA ((ContinuousLinearMap.coe_le_coe_iff
        (0 : B ℋ) A.toContinuousLinearMap).mpr heA)
    rw [cfc_apply_of_not_predicate A hA,
      cfc_apply_of_not_predicate (e A) heA, map_zero]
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
theorem _root_.solution {σ : L ℋ} (hσ : 0 ≤ σ) :
    Filter.Tendsto (fun α : ℝ => CFC.rpow σ ((1 - α) / (2 * α))) Filter.atTop
      (nhds (CFC.rpow σ (-(1/2)))) := by
  have hσc : (0 : B ℋ) ≤ σ.toContinuousLinearMap :=
    (ContinuousLinearMap.coe_le_coe_iff _ _).mp (by simpa using hσ)
  have h := tendsto_rpow_exponent_atTop_clm hσc
  have hi : Continuous (fun A : B ℋ => (A : L ℋ)) := by
    simpa using LinearMap.continuous_of_finiteDimensional
      ((LinearMap.toContinuousLinearMap : L ℋ ≃ₗ[ℂ] B ℋ).symm.toLinearMap)
  have hc := (hi.tendsto (CFC.rpow σ.toContinuousLinearMap (-(1/2)))).comp h
  have hrpow (p : ℝ) : ((CFC.rpow σ.toContinuousLinearMap p : B ℋ) : L ℋ) =
      CFC.rpow σ p := by
    calc
      ((CFC.rpow σ.toContinuousLinearMap p : B ℋ) : L ℋ) =
          ((CFC.rpow σ p).toContinuousLinearMap : L ℋ) :=
        congrArg (fun A : B ℋ => (A : L ℋ))
          (main_rpow_toContinuousLinearMap σ p).symm
      _ = CFC.rpow σ p := rfl
  have hfun : (fun α : ℝ =>
      ((CFC.rpow σ.toContinuousLinearMap ((1 - α) / (2 * α)) : B ℋ) : L ℋ)) =
      (fun α : ℝ => CFC.rpow σ ((1 - α) / (2 * α))) :=
    funext fun α => hrpow ((1 - α) / (2 * α))
  rw [Function.comp_def, hfun, hrpow (-(1/2))] at hc
  exact hc
end SandwichedRenyiRelativeEntropy
