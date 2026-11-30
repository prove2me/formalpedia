-- Prove2me | solution 1 for GlobalTheory.MomOne.LiftChange.norm_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:58:25.389936+00:00
-- url     : https://prove2.me/submissions/94c15fc5-4567-4970-af1b-3050fa2bc105

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul
import Definitions.hex_37.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmThetaOperatorInvariantOfLiftCongrOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators ComplexOrder
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.LiftChange
variable {g : ℕ}
open scoped ComplexConjugate BigOperators ComplexOrder
variable {g : ℕ}
namespace GlobalTheory.MomOne.LiftChange
namespace _root_.GlobalTheory.MomOne.LiftChange
theorem _root_.solution {d : ℕ} (hd : d % 4 = 3) {eps : ℂ}
    (h : eps ∈ _root_.Formalism.L2.Ker.JMB.OK d) :
    eps ∈ _root_.Formalism.L2.Ker.JMB.Qbar ∧ conj eps ∈ _root_.Formalism.L2.Ker.JMB.Qbar ∧ ∃ N : ℤ, eps * conj eps = N := by
  unfold _root_.Formalism.L2.Ker.JMB.OK at h
  obtain ⟨u, v, rfl⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = 4 * k + 3 := ⟨d / 4, by omega⟩
  have hs : ((√((4 * k + 3 : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 = 4 * (k : ℂ) + 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    ring
  have hw : _root_.Formalism.L2.Ker.JMB.w0 (4 * k + 3) = (1 + Complex.I * (√((4 * k + 3 : ℕ) : ℝ) : ℂ)) / 2 := by
    unfold _root_.Formalism.L2.Ker.JMB.w0 _root_.Formalism.L2.Ker.JMB.rtd
    rfl
  have hconj : conj (_root_.Formalism.L2.Ker.JMB.w0 (4 * k + 3)) = 1 - _root_.Formalism.L2.Ker.JMB.w0 (4 * k + 3) := by
    rw [hw]
    simp only [map_div₀, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal,
      map_ofNat]
    ring
  have hquad : _root_.Formalism.L2.Ker.JMB.w0 (4 * k + 3) ^ 2 - _root_.Formalism.L2.Ker.JMB.w0 (4 * k + 3) + ((k : ℂ) + 1) = 0 := by
    rw [hw]
    linear_combination ((√((4 * k + 3 : ℕ) : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq + (-1 / 4 : ℂ) * hs
  have halg : _root_.Formalism.L2.Ker.JMB.w0 (4 * k + 3) ∈ _root_.Formalism.L2.Ker.JMB.Qbar := by
    unfold _root_.Formalism.L2.Ker.JMB.Qbar
    rw [mem_algebraicClosure_iff]
    refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C ((k : ℚ) + 1), ?_, ?_⟩
    · intro h0
      have := congrArg (Polynomial.eval 0) h0
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_zero] at this
      linarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)]
    · simp only [map_add, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      push_cast
      linear_combination hquad
  have hmem : ∀ a b : ℤ, (a : ℂ) + (b : ℂ) * _root_.Formalism.L2.Ker.JMB.w0 (4 * k + 3) ∈ _root_.Formalism.L2.Ker.JMB.Qbar := fun a b =>
    add_mem (intCast_mem _ a) (mul_mem (intCast_mem _ b) halg)
  refine ⟨hmem u v, ?_, ⟨u ^ 2 + u * v + v ^ 2 * ((k : ℤ) + 1), ?_⟩⟩
  · have : conj ((u : ℂ) + (v : ℂ) * _root_.Formalism.L2.Ker.JMB.w0 (4 * k + 3)) =
        ((u + v : ℤ) : ℂ) + ((-v : ℤ) : ℂ) * _root_.Formalism.L2.Ker.JMB.w0 (4 * k + 3) := by
      rw [map_add, map_mul, hconj]
      simp only [map_intCast]
      push_cast
      ring
    rw [this]
    exact hmem _ _
  · rw [map_add, map_mul, hconj]
    simp only [map_intCast]
    push_cast
    linear_combination (-(v : ℂ) ^ 2) * hquad
end _root_.GlobalTheory.MomOne.LiftChange
end GlobalTheory.MomOne.LiftChange
