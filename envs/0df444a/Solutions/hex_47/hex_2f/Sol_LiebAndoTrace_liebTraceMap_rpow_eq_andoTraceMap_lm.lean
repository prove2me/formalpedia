-- Prove2me | solution 1 for LiebAndoTrace.liebTraceMap_rpow_eq_andoTraceMap_lm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:54:56.255512+00:00
-- url     : https://prove2.me/submissions/efcd0793-d274-40ce-bdc3-8caaf5b7fe83

import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
import Definitions.hex_1b.hex_64.Def_Quantum_TraceInequality_LiebAndo_TraceMapLM
import Definitions.hex_c4.hex_75.Def_Quantum_TraceInequality_LiebAndo_LinearMapsDirect
import Theorems.hex_b3.hex_f8.Thm_CFCTransport_cfc_rpow_toCLM
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


section
open QuantumState LownerHeinzTheorem GeneralizedPerspectiveFunction
open HilbertSchmidtOperatorSpace OperatorGeometricMean Module.End Polynomial
namespace LiebAndoTrace
universe u
variable {ℋ : Type u} [Qudit ℋ]
private lemma toCLM_rpow (A : L ℋ) (p : ℝ) :
    (A ^ p).toContinuousLinearMap = A.toContinuousLinearMap ^ p := by
  simpa only [CFC.rpow_eq_pow] using CFCTransport.cfc_rpow_toCLM A p
variable [Nontrivial ℋ]
end LiebAndoTrace
end

set_option autoImplicit true
open QuantumState LownerHeinzTheorem GeneralizedPerspectiveFunction
open HilbertSchmidtOperatorSpace OperatorGeometricMean Module.End Polynomial
open LiebAndoTrace
universe u
variable {ℋ : Type u} [Qudit ℋ]
attribute [local instance] LiebAndoTrace.linearTraceNonnegSpectrumClass
variable [Nontrivial ℋ]
omit [Nontrivial ℋ]
namespace LiebAndoTrace
theorem _root_.solution {q r β : ℝ}
    (hβmul : β * (1 - q) = -r) (K A B : L ℋ)
    (hB : B ∈ SandwichedRenyiRelativeEntropy.pdSetLM (ℋ := ℋ)) :
    liebTraceMap q K A (B ^ β) = andoTraceMap q r K A B := by
  have hB0 : 0 ≤ B.toContinuousLinearMap :=
    (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ)
      B.toContinuousLinearMap (ha := hB.1)).2 fun _ hx => (hB.2 hx).le
  have hunit : IsUnit B.toContinuousLinearMap :=
    spectrum.isUnit_of_zero_notMem (R := ℝ) fun h0 =>
      (lt_irrefl (0 : ℝ)) (by simpa [Set.Ioi] using hB.2 h0)
  have hpow : (B ^ β) ^ (1 - q) = B ^ (-r) := by
    suffices h : ((B ^ β) ^ (1 - q)).toContinuousLinearMap =
        (B ^ (-r)).toContinuousLinearMap from
      congrArg ContinuousLinearMap.toLinearMap h
    rw [toCLM_rpow, toCLM_rpow, toCLM_rpow]
    by_cases hβzero : β = 0
    · have hrzero : r = 0 := by
        rw [hβzero] at hβmul
        linarith
      simp only [hβzero, hrzero, neg_zero]
      rw [CFC.rpow_zero _ hB0]
      exact CFC.one_rpow
    · rw [CFC.rpow_rpow _ _ _ hβzero (hunit.isStrictlyPositive hB0), hβmul]
  simp only [liebTraceMap, andoTraceMap, hpow]
end LiebAndoTrace
