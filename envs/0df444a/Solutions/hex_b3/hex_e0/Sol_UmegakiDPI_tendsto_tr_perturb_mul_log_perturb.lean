-- Prove2me | solution 1 for UmegakiDPI.tendsto_tr_perturb_mul_log_perturb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:54:24.304406+00:00
-- url     : https://prove2.me/submissions/41201b6b-5d08-4f8c-92e5-b6554e220f8b

import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_b5.hex_85.Def_Quantum_QuantumEntropy_Common_FaithfulApproximation
import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_2d.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_Continuity
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_bc.hex_7c.Thm_TensorCFC_cfc_real_apply_eigenvector
import Theorems.hex_7c.hex_8d.Thm_TensorCFC_mem_spectrum_real_of_eigenvector
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
open UmegakiDPI
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace UmegakiDPI
theorem _root_.solution {ρ σ : B ℋ}
    (hσ : 0 ≤ σ)
    (hsupp : SupportLE (ρ : L ℋ) (σ : L ℋ)) :
    Filter.Tendsto (fun ε : ℝ =>
      (Tr (((ρ + (ε : ℂ) • 1) *
        CFC.log (σ + (ε : ℂ) • 1) : B ℋ) : L ℋ)).re)
      (𝓝[>] (0:ℝ))
      (𝓝 ((Tr ((ρ * CFC.log σ : B ℋ) : L ℋ)).re)) := by
  change Filter.Tendsto (fun ε : ℝ =>
      (Tr (ContinuousLinearMap.toLinearMap
        ((ρ + (ε : ℂ) • 1) * CFC.log (σ + (ε : ℂ) • 1)))).re)
    (𝓝[>] (0 : ℝ))
    (𝓝 ((Tr (ContinuousLinearMap.toLinearMap (ρ * CFC.log σ))).re))
  classical
  have hσ_sa : IsSelfAdjoint σ := IsSelfAdjoint.of_nonneg hσ
  have hσ_pos : σ.IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive σ).mp hσ
  have hσ_sym := hσ_pos.isSymmetric
  change LinearMap.ker σ.toLinearMap ≤ LinearMap.ker ρ.toLinearMap at hsupp
  set n := Module.finrank ℂ ℋ with hn_def
  have hn : Module.finrank ℂ ℋ = n := rfl
  set b := hσ_sym.eigenvectorBasis hn with hb
  set eig := hσ_sym.eigenvalues hn with heig
  have h_eig_apply : ∀ i, σ (b i) = ((eig i : ℝ) : ℂ) • b i :=
    hσ_sym.apply_eigenvectorBasis hn
  have hb_ne : ∀ i, b i ≠ 0 := fun i => b.orthonormal.ne_zero i
  have hbb : ∀ i, inner ℂ (b i) (b i) = (1 : ℂ) := fun i => b.inner_eq_one i
  set c : Fin n → ℝ := fun i => (inner ℂ (b i) (ρ (b i))).re with hc_def
  have hc0 : ∀ i, eig i = 0 → c i = 0 := by
    intro i hi
    have hρb : ρ (b i) = 0 := hsupp <| by
      rw [LinearMap.mem_ker]; change σ (b i) = 0; rw [h_eig_apply i, hi]; simp
    simp only [hc_def, hρb, inner_zero_right, Complex.zero_re]
  have hev : ∀ (ε : ℝ) (i),
      (σ + (ε : ℂ) • (1 : B ℋ)) (b i) = ((eig i + ε : ℝ) : ℂ) • b i := by
    intro ε i
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, h_eig_apply i]
    rw [← add_smul]; norm_cast
  have hsa : ∀ (ε : ℝ),
      IsSelfAdjoint (σ + (ε : ℂ) • (1 : B ℋ)) := by
    intro ε
    rw [IsSelfAdjoint, star_add, hσ_sa.star_eq, star_smul, star_one, Complex.star_def,
      Complex.conj_ofReal]
  have hlog_apply : ∀ (ε : ℝ) (i),
      CFC.log (σ + (ε : ℂ) • 1) (b i) = ((Real.log (eig i + ε) : ℝ) : ℂ) • b i := by
    intro ε i
    exact TensorCFC.cfc_real_apply_eigenvector (hsa ε) Real.log (hev ε i)
      (TensorCFC.mem_spectrum_real_of_eigenvector (hb_ne i) (hev ε i))
  have hinner : ∀ (ε : ℝ) (i),
      (inner ℂ (b i) ((ρ + (ε : ℂ) • 1) (b i))).re = c i + ε := by
    intro ε i
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, inner_add_right, inner_smul_right, hbb i, mul_one,
      Complex.add_re, hc_def, Complex.ofReal_re]
  have hexpand : ∀ ε : ℝ,
      (Tr (ContinuousLinearMap.toLinearMap
        ((ρ + (ε : ℂ) • 1) * CFC.log (σ + (ε : ℂ) • 1)))).re =
        ∑ i, Real.log (eig i + ε) * (c i + ε) := by
    intro ε
    change (Tr (((ρ + (ε : ℂ) • 1) *
      CFC.log (σ + (ε : ℂ) • 1)).toLinearMap)).re = _
    rw [LinearMap.trace_eq_sum_inner
      (T := ((ρ + (ε : ℂ) • 1) * CFC.log (σ + (ε : ℂ) • 1)).toLinearMap) b,
      Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (inner ℂ (b i)
      (((ρ + (ε : ℂ) • 1) * CFC.log (σ + (ε : ℂ) • 1)) (b i))).re = _
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hlog_apply ε i,
      map_smul, inner_smul_right, Complex.re_ofReal_mul, hinner ε i]
  have hlimval :
      (Tr (ContinuousLinearMap.toLinearMap (ρ * CFC.log σ))).re =
        ∑ i, Real.log (eig i) * c i := by
    simpa only [Complex.ofReal_zero, zero_smul, add_zero] using hexpand 0
  rw [hlimval, show (fun ε : ℝ =>
      (Tr (ContinuousLinearMap.toLinearMap
        ((ρ + (ε : ℂ) • 1) * CFC.log (σ + (ε : ℂ) • 1)))).re) =
        (fun ε => ∑ i, Real.log (eig i + ε) * (c i + ε)) from funext hexpand]
  apply tendsto_finset_sum
  intro i _
  have haddci : Filter.Tendsto (fun ε : ℝ => c i + ε) (𝓝[>] (0:ℝ)) (𝓝 (c i)) := by
    have : Filter.Tendsto (fun ε : ℝ => c i + ε) (𝓝 (0:ℝ)) (𝓝 (c i + 0)) :=
      (continuous_const.add continuous_id).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  by_cases hi : eig i = 0
  · rw [hi, hc0 i hi]
    simp only [Real.log_zero, mul_zero, zero_add]
    have hnml : Filter.Tendsto (fun ε : ℝ => Real.log ε * ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa [Real.negMulLog, mul_comm] using
        (Real.continuous_negMulLog.tendsto 0).neg.mono_left nhdsWithin_le_nhds
    exact hnml
  · have heig_pos : 0 < eig i :=
      lt_of_le_of_ne (hσ_pos.toLinearMap.nonneg_eigenvalues hn i) (Ne.symm hi)
    have hlog : Filter.Tendsto (fun ε : ℝ => Real.log (eig i + ε)) (𝓝[>] (0:ℝ))
        (𝓝 (Real.log (eig i))) := by
      simpa [Function.comp_def, add_zero] using ((Real.continuousAt_log (by simpa using ne_of_gt heig_pos)).comp
        ((continuous_const.add continuous_id).tendsto 0)).mono_left nhdsWithin_le_nhds
    exact hlog.mul haddci
end UmegakiDPI
