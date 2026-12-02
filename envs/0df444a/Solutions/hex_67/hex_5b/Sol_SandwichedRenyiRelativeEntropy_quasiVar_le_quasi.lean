-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.quasiVar_le_quasi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:27:40.415262+00:00
-- url     : https://prove2.me/submissions/8b0b6dd7-c3b1-4402-86d0-8ef727346da5

import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore
import Theorems.hex_86.hex_e4.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_eq_direct
import Theorems.hex_d9.hex_2e.Thm_SandwichedRenyiRelativeEntropy_quasiVar_eq_direct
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
import Theorems.hex_63.hex_b0.Thm_trace_young_inequality
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


section
open QuantumState
open scoped ComplexOrder NNReal Topology
namespace SandwichedRenyiRelativeEntropy
section Definition
open LiebAndoTrace GeneralizedPerspectiveFunction
universe uDef
variable {ℋ : Type uDef} [Qudit ℋ]
variable [Nontrivial ℋ]
end Definition
section VariationalRepresentation
universe u
variable {ℋ : Type u} [Qudit ℋ]
private lemma trace_conj_cancel {P Q ρ H : L ℋ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    Tr ((P * ρ * P) * (Q * H * Q)) = Tr (H * ρ) := by
  have h1 : (P * ρ * P) * (Q * H * Q) = P * (ρ * H) * Q := by
    have : P * (ρ * (P * (Q * (H * Q)))) = P * (ρ * (H * Q)) := by
      congr 2; rw [show P * (Q * (H * Q)) = (P * Q) * (H * Q) from by
        simp only [mul_assoc]]; rw [hPQ, one_mul]
    simp only [mul_assoc] at this ⊢; exact this
  rw [h1]
  rw [show P * (ρ * H) * Q = P * (ρ * H) * Q from rfl]
  rw [LinearMap.trace_mul_comm (R := ℂ) (M := ℋ) (P * (ρ * H)) Q, ← mul_assoc Q P, hQP, one_mul]
  exact (LinearMap.trace_mul_comm (R := ℂ) (M := ℋ) H ρ).symm
private lemma young_to_variational {a b c : ℂ} {p q : ℝ}
    (hp : 1 < p) (hpq : p.HolderConjugate q)
    (h : a ≤ b / ↑p + c / ↑q) :
    ↑p * a - ↑(p - 1) * c ≤ b := by
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp_nn : (0 : ℂ) ≤ ↑p := by exact_mod_cast le_of_lt hp_pos
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hp_pos
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpq.right_pos
  rw [sub_le_iff_le_add]
  calc ↑p * a
      ≤ ↑p * (b / ↑p + c / ↑q) := mul_le_mul_of_nonneg_left h hp_nn
    _ = b + ↑p * c / ↑q := by rw [mul_add, mul_div_assoc]; congr 1; field_simp
    _ = b + ↑(p - 1) * c := by
        congr 1; rw [show (p - 1 : ℝ) = p - 1 from rfl]
        rw [show q = p / (p - 1) from hpq.conjugate_eq]; push_cast; field_simp
end VariationalRepresentation
end SandwichedRenyiRelativeEntropy
end

set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
universe u
variable {ℋ : Type u} [Qudit ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {α : ℝ} (hα : 1 < α) {ρ σ H : L ℋ}
    (hρ : ρ.IsPositive) (hσ : σ.IsPositive) (hH : H.IsPositive)
    (hσ_unit : IsUnit σ) :
    quasiVar α ρ σ H ≤ sandwichedQuasi α ρ σ := by
  set β' : ℝ := (1 - α) / (2 * α) with hβ'_def
  set P := CFC.rpow σ β' with hP_def
  set Q := CFC.rpow σ (-β') with hQ_def
  set X := P * ρ * P with hX_def
  set Y := Q * H * Q with hY_def
  have hσ_nn : (0 : L ℋ) ≤ σ :=
    (LinearMap.nonneg_iff_isPositive σ).2 hσ
  have hX_pos : X.IsPositive := by
    rw [hX_def]
    exact QuantumChannel.isPositive_conj (IsSelfAdjoint.of_nonneg CFC.rpow_nonneg) hρ
  have hY_pos : Y.IsPositive := by
    rw [hY_def]
    exact QuantumChannel.isPositive_conj (IsSelfAdjoint.of_nonneg CFC.rpow_nonneg) hH
  have hPQ : P * Q = 1 := by
    change CFC.rpow σ β' * CFC.rpow σ (-β') = 1
    exact CFC.rpow_mul_rpow_neg β' (hσ_unit.isStrictlyPositive hσ_nn)
  have hQP : Q * P = 1 := by
    change CFC.rpow σ (-β') * CFC.rpow σ β' = 1
    exact CFC.rpow_neg_mul_rpow β' (hσ_unit.isStrictlyPositive hσ_nn)
  set q := α / (α - 1) with hq_def
  have hpq : α.HolderConjugate q :=
    Real.HolderConjugate.conjExponent hα
  have hYoung := trace_young_inequality hpq X Y hX_pos hY_pos
  have h_xy : Tr (X * Y) = Tr (H * ρ) :=
    trace_conj_cancel hPQ hQP
  have h_Xα : Tr (CFC.rpow X α) = sandwichedQuasi α ρ σ := by
    simpa [hX_def, hP_def, hβ'_def] using
      (sandwichedQuasi_eq_direct α ρ σ).symm
  have h_Yq : Tr (CFC.rpow Y q) =
      Tr (CFC.rpow
        (CFC.rpow σ ((α - 1) / (2 * α)) * H *
          CFC.rpow σ ((α - 1) / (2 * α))) q) := by
    rw [hY_def, hQ_def, show -β' = (α - 1) / (2 * α) by rw [hβ'_def]; ring]
  rw [quasiVar_eq_direct, ← h_Xα, ← h_Yq, ← h_xy]
  exact young_to_variational hα hpq hYoung
end SandwichedRenyiRelativeEntropy
