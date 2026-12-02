-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.faithfulApprox_one_pdSetLM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:59:18.821184+00:00
-- url     : https://prove2.me/submissions/c393e7bc-5b61-4006-88a1-ab184ddb9e63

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
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    (faithfulApprox Φ lam hlam0.le hlam1).toFun (1 : L ℋ) ∈ pdSetLM (ℋ := 𝒦) := by
  -- `F_λ 1_ℋ = (1-λ) Φ 1 + λ • (Tr 1_ℋ / d_𝒦) • 1_𝒦 = (1-λ) Φ 1 +
  -- (λ·d_ℋ/d_𝒦) • 1_𝒦`.
  have hdℋ_pos : 0 < (Module.finrank ℂ ℋ : ℝ) := by exact_mod_cast Module.finrank_pos
  have hd𝒦_pos : 0 < (Module.finrank ℂ 𝒦 : ℝ) := by exact_mod_cast Module.finrank_pos
  have h_F1 :
      (faithfulApprox Φ lam hlam0.le hlam1).toFun (1 : L ℋ) =
        ((1 - lam : ℝ) : ℂ) •
          Φ.toFun (1 : L ℋ) +
        ((lam * Module.finrank ℂ ℋ / Module.finrank ℂ 𝒦 : ℝ) : ℂ) •
          (1 : L 𝒦) := by
    change ((1 - lam : ℝ) : ℂ) • Φ.toFun (1 : L ℋ) +
      ((lam : ℝ) : ℂ) •
        ((Tr (1 : L ℋ) / (Module.finrank ℂ 𝒦 : ℂ)) • (1 : L 𝒦)) = _
    rw [LinearMap.trace_one]
    simp only [smul_smul]
    congr 2
    push_cast
    ring
  rw [h_F1]
  -- `(1-λ) Φ 1 ≥ 0` (since `1 ≥ 0`, `Φ` preserves `≥ 0`, `1-λ ≥ 0`).
  have h_Φ1_nn : (0 : L 𝒦) ≤ Φ.toFun (1 : L ℋ) :=
    map_nonneg Φ.toCompletelyPositiveMap zero_le_one
  have h_coef_nn : (0 : ℂ) ≤ ((1 - lam : ℝ) : ℂ) :=
    Complex.zero_le_real.mpr (by linarith)
  have h_first_nn : (0 : L 𝒦) ≤
      ((1 - lam : ℝ) : ℂ) • Φ.toFun (1 : L ℋ) :=
    smul_nonneg h_coef_nn h_Φ1_nn
  -- Use `pos_smul_one_pdSetLM` for the positive scalar multiple of the identity.
  have h_second_pd :
      ((lam * Module.finrank ℂ ℋ / Module.finrank ℂ 𝒦 : ℝ) : ℂ) •
          (1 : L 𝒦) ∈ pdSetLM (ℋ := 𝒦) :=
    pos_smul_one_pdSetLM (div_pos (mul_pos hlam0 hdℋ_pos) hd𝒦_pos)
  exact pdSetLM_add_nonneg h_first_nn h_second_pd
end SandwichedRenyiRelativeEntropy
