-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.quasiVarOpt_eq_quasi_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:27:39.910536+00:00
-- url     : https://prove2.me/submissions/f0e29a21-7422-4e32-b18e-634d9e816557

import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore
import Theorems.hex_86.hex_e4.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_eq_direct
import Theorems.hex_d9.hex_2e.Thm_SandwichedRenyiRelativeEntropy_quasiVar_eq_direct
import Theorems.hex_12.hex_5c.Thm_SandwichedRenyiRelativeEntropy_quasiVarOpt_eq_direct
import Theorems.hex_6b.hex_19.Thm_SandwichedRenyiRelativeEntropy_trace_mul_comm
import Theorems.hex_e1.hex_75.Thm_SandwichedRenyiRelativeEntropy_isSelfAdjoint_rpow
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_80.hex_54.Thm_QuantumChannel_isPositive_conj
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
universe u
variable {ℋ : Type u} [Qudit ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ρ σ : L ℋ}
    (hρ : ρ.IsPositive) (hσ : σ.IsPositive)
    (hσ_unit : IsUnit σ) (hρ_unit : IsUnit ρ) :
    quasiVar α ρ σ (quasiVarOpt α ρ σ) = sandwichedQuasi α ρ σ := by
  set β' : ℝ := (1 - α) / (2 * α) with hβ'_def
  set P := CFC.rpow σ β' with hP_def
  set Q := CFC.rpow σ (-β') with hQ_def
  set X := P * ρ * P with hX_def
  have hσ_nn : (0 : L ℋ) ≤ σ :=
    (LinearMap.nonneg_iff_isPositive σ).2 hσ
  have hP_sa : IsSelfAdjoint P :=
    IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have hX_pos : X.IsPositive := by
    rw [hX_def]
    exact QuantumChannel.isPositive_conj hP_sa hρ
  have hX_nn : (0 : L ℋ) ≤ X :=
    (LinearMap.nonneg_iff_isPositive X).2 hX_pos
  set H_opt := P * CFC.rpow X (α - 1) * P with hH_opt_def
  have hopt : quasiVarOpt α ρ σ = H_opt := by
    simpa [hH_opt_def, hX_def, hP_def, hβ'_def] using
      quasiVarOpt_eq_direct α ρ σ
  rw [hopt]
  have hP_unit : IsUnit P := hσ_unit.cfcRpow β' hσ_nn
  have hX_unit : IsUnit X := (hP_unit.mul hρ_unit).mul hP_unit
  have hPQ : P * Q = 1 := by
    change CFC.rpow σ β' * CFC.rpow σ (-β') = 1
    exact CFC.rpow_mul_rpow_neg β' (hσ_unit.isStrictlyPositive hσ_nn)
  have hQP : Q * P = 1 := by
    change CFC.rpow σ (-β') * CFC.rpow σ β' = 1
    exact CFC.rpow_neg_mul_rpow β' (hσ_unit.isStrictlyPositive hσ_nn)
  have hY_opt : Q * H_opt * Q = CFC.rpow X (α - 1) := by
    simp only [hH_opt_def, mul_assoc, hPQ, mul_one]
    rw [← mul_assoc, hQP, one_mul]
  have hα_sub_neg : (α - 1 : ℝ) < 0 := by linarith
  have hα_sub_ne : (α - 1 : ℝ) ≠ 0 := ne_of_lt hα_sub_neg
  have hYq_eq : CFC.rpow (CFC.rpow X (α - 1)) (α / (α - 1)) =
      CFC.rpow X α := by
    calc
      _ = CFC.rpow X ((α - 1) * (α / (α - 1))) :=
        CFC.rpow_rpow X (α - 1) (α / (α - 1)) hα_sub_ne (hX_unit.isStrictlyPositive hX_nn)
      _ = _ := by congr 1; field_simp
  have hXX_eq : X * CFC.rpow X (α - 1) = CFC.rpow X α := by
    calc
      X * CFC.rpow X (α - 1) = CFC.rpow X 1 * CFC.rpow X (α - 1) := by
        exact congrArg (fun Y => Y * CFC.rpow X (α - 1))
          (CFC.rpow_one X hX_nn).symm
      _ = CFC.rpow X (1 + (α - 1)) :=
        (CFC.rpow_add hX_unit).symm
      _ = CFC.rpow X α := by
        congr 1
        ring
  have hTr_Hρ : Tr (H_opt * ρ) =
      Tr (X * CFC.rpow X (α - 1)) := by
    rw [hH_opt_def]
    simpa only [hX_def, mul_assoc] using
      LinearMap.trace_mul_comm (R := ℂ) (M := ℋ) (P * CFC.rpow X (α - 1)) (P * ρ)
  have hα_ne : α ≠ 0 := ne_of_gt hα0
  have hexp : (α - 1 : ℝ) / (2 * α) = -β' := by
    rw [hβ'_def]
    field_simp [hα_ne]
    ring
  have h_penalty : CFC.rpow
      (CFC.rpow σ ((α - 1) / (2 * α)) * H_opt *
        CFC.rpow σ ((α - 1) / (2 * α))) (α / (α - 1)) =
      CFC.rpow X α := by
    rw [hexp, ← hQ_def, hY_opt, hYq_eq]
  have h_sand_power : CFC.rpow
      (CFC.rpow σ ((1 - α) / (2 * α)) * ρ *
        CFC.rpow σ ((1 - α) / (2 * α))) α = CFC.rpow X α := by
    rw [hX_def, hP_def, hβ'_def]
  rw [quasiVar_eq_direct, sandwichedQuasi_eq_direct]
  rw [h_penalty, h_sand_power, hTr_Hρ, hXX_eq]
  set T := Tr (CFC.rpow X α)
  push_cast
  ring_nf
end SandwichedRenyiRelativeEntropy
