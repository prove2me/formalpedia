-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.faithfulApprox_pdSetLM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:59:20.728259+00:00
-- url     : https://prove2.me/submissions/bf0e71e5-b2fa-4abb-a445-8e672aa83da2

import Definitions.hex_00.hex_b7.Def_Quantum_QuantumEntropy_Common_SupportOrder
import Definitions.hex_38.hex_5a.Def_Quantum_QuantumEntropy_Common_PositiveDefinitePerturbation
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_10.hex_b8.Def_Quantum_QuantumEntropy_Common_TraceReCore
import Definitions.hex_b5.hex_85.Def_Quantum_QuantumEntropy_Common_FaithfulApproximation
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_b3.hex_c1.Thm_QuantumEntropy_trace_re_pos_of_ne_zero
import Theorems.hex_52.hex_77.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_add_nonneg
import Theorems.hex_a2.hex_4c.Thm_SandwichedRenyiRelativeEntropy_pos_smul_one_pdSetLM
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ℋ 𝒦 : Type u} [Qudit ℋ] [Nontrivial ℋ] [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : QuantumChannel.CPTP ℋ 𝒦)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {ρ : L ℋ} (hρ : 0 ≤ ρ) (hρ0 : ρ ≠ 0) :
    (faithfulApprox Φ lam hlam0.le hlam1).toFun ρ ∈ pdSetLM (ℋ := 𝒦) := by
  have hd_pos : 0 < (Module.finrank ℂ 𝒦 : ℝ) := by exact_mod_cast Module.finrank_pos
  have hTrρ_pos : 0 < (Tr ρ).re := QuantumEntropy.trace_re_pos_of_ne_zero hρ hρ0
  -- `Tr ρ` is real (`ρ` non-negative, hence self-adjoint).
  have hTr_im : (Tr ρ).im = 0 := by
    have h : (0 : ℂ) ≤ Tr ρ :=
      ((LinearMap.nonneg_iff_isPositive ρ).mp hρ).trace_nonneg
    rw [Complex.le_def] at h
    exact h.2.symm
  have hTr_real : Tr ρ = ((Tr ρ).re : ℂ) := by
    apply Complex.ext <;> simp [hTr_im]
  have hscalar : ((lam : ℝ) : ℂ) * (Tr ρ / (Module.finrank ℂ 𝒦 : ℂ)) =
      ((lam * (Tr ρ).re / Module.finrank ℂ 𝒦 : ℝ) : ℂ) := by
    set t : ℝ := (Tr ρ).re with ht
    rw [hTr_real]; push_cast; ring
  have h_Fρ :
      (faithfulApprox Φ lam hlam0.le hlam1).toFun ρ =
        ((1 - lam : ℝ) : ℂ) •
          Φ.toFun ρ +
        ((lam * (Tr ρ).re / Module.finrank ℂ 𝒦 : ℝ) : ℂ) •
          (1 : L 𝒦) := by
    change ((1 - lam : ℝ) : ℂ) • Φ.toFun ρ +
      ((lam : ℝ) : ℂ) •
        ((Tr ρ / (Module.finrank ℂ 𝒦 : ℂ)) • (1 : L 𝒦)) = _
    simp only [smul_smul]
    change ((1 - lam : ℝ) : ℂ) •
        Φ.toFun ρ +
      (((lam : ℝ) : ℂ) * (Tr ρ / (Module.finrank ℂ 𝒦 : ℂ))) •
        (1 : L 𝒦) = _
    rw [hscalar]
  rw [h_Fρ]
  have hΦρ_nn : (0 : L 𝒦) ≤ Φ.toFun ρ :=
    map_nonneg Φ.toCompletelyPositiveMap hρ
  have h_first_nn : (0 : L 𝒦) ≤
      ((1 - lam : ℝ) : ℂ) • Φ.toFun ρ :=
    smul_nonneg (Complex.zero_le_real.mpr (by linarith)) hΦρ_nn
  have h_second_pd :
      ((lam * (Tr ρ).re / Module.finrank ℂ 𝒦 : ℝ) : ℂ) •
          (1 : L 𝒦) ∈ pdSetLM (ℋ := 𝒦) :=
    pos_smul_one_pdSetLM (div_pos (mul_pos hlam0 hTrρ_pos) hd_pos)
  exact pdSetLM_add_nonneg h_first_nn h_second_pd
end SandwichedRenyiRelativeEntropy
