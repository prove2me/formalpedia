-- Prove2me | solution 1 for UmegakiDPI.tendsto_tr_faithful_cross
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:55:48.815954+00:00
-- url     : https://prove2.me/submissions/5f96488b-effb-4749-ba69-31643ace56b2

import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_b5.hex_85.Def_Quantum_QuantumEntropy_Common_FaithfulApproximation
import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_2d.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_Continuity
import Theorems.hex_13.hex_7e.Thm_UmegakiDPI_tendsto_lam_log_lam_mul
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
theorem _root_.solution {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    {A B : 𝒦 →L[ℂ] 𝒦} (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hsupp : SupportLE (B : L 𝒦) (A : L 𝒦))
    {cA cB : ℝ} (hcA : 0 < cA) :
    Filter.Tendsto (fun lam : ℝ =>
        (Tr (((((1 - lam : ℝ) : ℂ) • B + ((lam * cB : ℝ) : ℂ) • 1) *
            CFC.log (((1 - lam : ℝ) : ℂ) • A +
              ((lam * cA : ℝ) : ℂ) • 1) : 𝒦 →L[ℂ] 𝒦) : L 𝒦)).re)
      (𝓝[>] (0:ℝ))
      (𝓝 ((Tr ((B * CFC.log A : 𝒦 →L[ℂ] 𝒦) : L 𝒦)).re)) := by
  change Filter.Tendsto (fun lam : ℝ =>
      (Tr (ContinuousLinearMap.toLinearMap
        ((((1 - lam : ℝ) : ℂ) • B + ((lam * cB : ℝ) : ℂ) • 1) *
          CFC.log (((1 - lam : ℝ) : ℂ) • A +
            ((lam * cA : ℝ) : ℂ) • 1)))).re)
    (𝓝[>] (0 : ℝ))
    (𝓝 ((Tr (ContinuousLinearMap.toLinearMap (B * CFC.log A))).re))
  classical
  have hA_sa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
  have hA_pos : A.IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive A).mp hA
  have hA_sym := hA_pos.isSymmetric
  change LinearMap.ker A.toLinearMap ≤ LinearMap.ker B.toLinearMap at hsupp
  set n := Module.finrank ℂ 𝒦 with hn_def
  have hn : Module.finrank ℂ 𝒦 = n := rfl
  set b := hA_sym.eigenvectorBasis hn with hb
  set eig := hA_sym.eigenvalues hn with heig
  have h_eig_apply : ∀ i, A (b i) = ((eig i : ℝ) : ℂ) • b i :=
    hA_sym.apply_eigenvectorBasis hn
  have hb_ne : ∀ i, b i ≠ 0 := fun i => b.orthonormal.ne_zero i
  have hbb : ∀ i, inner ℂ (b i) (b i) = (1 : ℂ) := fun i => b.inner_eq_one i
  set d : Fin n → ℝ := fun i => (inner ℂ (b i) (B (b i))).re with hd_def
  have hd0 : ∀ i, eig i = 0 → d i = 0 := by
    intro i hi
    have hBb : B (b i) = 0 := hsupp <| by
      rw [LinearMap.mem_ker]; change A (b i) = 0; rw [h_eig_apply i, hi]; simp
    simp only [hd_def, hBb, inner_zero_right, Complex.zero_re]
  have hev : ∀ (lam : ℝ) (i),
      (((1 - lam : ℝ) : ℂ) • A +
        ((lam * cA : ℝ) : ℂ) • (1 : 𝒦 →L[ℂ] 𝒦)) (b i)
        = (((1 - lam) * eig i + lam * cA : ℝ) : ℂ) • b i := by
    intro lam i
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, h_eig_apply i, smul_smul]
    rw [← add_smul]; push_cast; ring_nf
  have hsa : ∀ (lam : ℝ), IsSelfAdjoint
      (((1 - lam : ℝ) : ℂ) • A +
        ((lam * cA : ℝ) : ℂ) • (1 : 𝒦 →L[ℂ] 𝒦)) := by
    intro lam
    rw [IsSelfAdjoint, star_add, star_smul, hA_sa.star_eq, star_smul, star_one,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  have hlog_apply : ∀ (lam : ℝ) (i),
      CFC.log (((1 - lam : ℝ) : ℂ) • A + ((lam * cA : ℝ) : ℂ) • 1) (b i)
        = ((Real.log ((1 - lam) * eig i + lam * cA) : ℝ) : ℂ) • b i := by
    intro lam i
    exact TensorCFC.cfc_real_apply_eigenvector (hsa lam) Real.log (hev lam i)
      (TensorCFC.mem_spectrum_real_of_eigenvector (hb_ne i) (hev lam i))
  have hinner : ∀ (lam : ℝ) (i),
      (inner ℂ (b i) ((((1 - lam : ℝ) : ℂ) • B + ((lam * cB : ℝ) : ℂ) • 1) (b i))).re
        = (1 - lam) * d i + lam * cB := by
    intro lam i
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      inner_add_right, inner_smul_right, inner_smul_right, hbb i, mul_one, Complex.add_re,
      Complex.re_ofReal_mul, Complex.ofReal_re, hd_def]
  have hexpand : ∀ lam : ℝ,
      (Tr (ContinuousLinearMap.toLinearMap
        ((((1 - lam : ℝ) : ℂ) • B + ((lam * cB : ℝ) : ℂ) • 1) *
          CFC.log (((1 - lam : ℝ) : ℂ) • A +
            ((lam * cA : ℝ) : ℂ) • 1)))).re
        = ∑ i, Real.log ((1 - lam) * eig i + lam * cA) * ((1 - lam) * d i + lam * cB) := by
    intro lam
    change (Tr (((((1 - lam : ℝ) : ℂ) • B + ((lam * cB : ℝ) : ℂ) • 1) *
      CFC.log (((1 - lam : ℝ) : ℂ) • A +
        ((lam * cA : ℝ) : ℂ) • 1)).toLinearMap)).re = _
    rw [LinearMap.trace_eq_sum_inner
        (T := ((((1 - lam : ℝ) : ℂ) • B + ((lam * cB : ℝ) : ℂ) • 1) *
          CFC.log (((1 - lam : ℝ) : ℂ) • A +
            ((lam * cA : ℝ) : ℂ) • 1)).toLinearMap) b, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (inner ℂ (b i)
      (((((1 - lam : ℝ) : ℂ) • B + ((lam * cB : ℝ) : ℂ) • 1) *
        CFC.log (((1 - lam : ℝ) : ℂ) • A +
          ((lam * cA : ℝ) : ℂ) • 1)) (b i))).re = _
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hlog_apply lam i,
      map_smul, inner_smul_right, Complex.re_ofReal_mul, hinner lam i]
  have hlimval :
      (Tr (ContinuousLinearMap.toLinearMap (B * CFC.log A))).re =
        ∑ i, Real.log (eig i) * d i := by
    simpa only [sub_zero, Complex.ofReal_one, one_smul, zero_mul, Complex.ofReal_zero, zero_smul,
      add_zero, one_mul] using hexpand 0
  rw [hlimval, show (fun lam : ℝ =>
        (Tr (ContinuousLinearMap.toLinearMap
          ((((1 - lam : ℝ) : ℂ) • B + ((lam * cB : ℝ) : ℂ) • 1) *
            CFC.log (((1 - lam : ℝ) : ℂ) • A +
              ((lam * cA : ℝ) : ℂ) • 1)))).re)
      = (fun lam => ∑ i, Real.log ((1 - lam) * eig i + lam * cA) * ((1 - lam) * d i + lam * cB))
        from funext hexpand]
  apply tendsto_finset_sum
  intro i _
  by_cases hi : eig i = 0
  · rw [hi, hd0 i hi]
    simp only [mul_zero, zero_add, Real.log_zero]
    -- term = log(lam*cA) * (lam*cB) → 0 ; target log 0 * 0 = 0
    simpa only [mul_zero] using
      ((tendsto_lam_log_lam_mul hcA).const_mul cB).congr (fun lam => by ring)
  · have heig_pos : 0 < eig i :=
      lt_of_le_of_ne (hA_pos.toLinearMap.nonneg_eigenvalues hn i) (Ne.symm hi)
    have hlogt : Filter.Tendsto (fun lam : ℝ => Real.log ((1 - lam) * eig i + lam * cA))
        (𝓝[>] (0:ℝ)) (𝓝 (Real.log (eig i))) := by
      have hin : Filter.Tendsto (fun lam : ℝ => (1 - lam) * eig i + lam * cA) (𝓝 (0:ℝ))
          (𝓝 (eig i)) := by
        simpa using
          (by fun_prop : Continuous fun lam : ℝ => (1 - lam) * eig i + lam * cA).tendsto 0
      exact ((Real.continuousAt_log (ne_of_gt heig_pos)).tendsto.comp hin).mono_left
        nhdsWithin_le_nhds
    have hdt : Filter.Tendsto (fun lam : ℝ => (1 - lam) * d i + lam * cB) (𝓝[>] (0:ℝ))
        (𝓝 (d i)) := by
      simpa using ((by fun_prop : Continuous fun lam : ℝ =>
        (1 - lam) * d i + lam * cB).tendsto 0).mono_left nhdsWithin_le_nhds
    exact hlogt.mul hdt
end UmegakiDPI
