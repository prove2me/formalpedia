-- Prove2me | solution 1 for DerivativeChainContinuation.certified_polynomial_graph
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:58:14.173192+00:00
-- url     : https://prove2.me/submissions/362ac680-3953-4656-be0d-2fcb40decf24

import Mathlib
import Definitions.hex_01.hex_1d.Def_DerivativeChainContinuation_CertifiedInverseGraph
import Definitions.hex_78.hex_54.Def_DerivativeChainContinuation_CertifiedPolynomialGraph
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_cb.hex_a8.Thm_DerivativeChainContinuation_certified_inverse_graph
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators



theorem real_power_polynomial_cons (n : ℕ) (c : Fin (n+1) → ℝ) (t : ℂ) :
    realPowerPolynomial c t=(c 0:ℂ)+t*realPowerPolynomial (fun i : Fin n => c i.succ) t := by
  unfold realPowerPolynomial
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem real_power_polynomial_split (n : ℕ) (c : Fin (n+2) → ℝ) (t : ℂ) :
    realPowerPolynomial c t=(c 0:ℂ)+(c (0:Fin (n+1)).succ:ℂ)*t+
      t^2*realPowerPolynomial (fun i : Fin n => c i.succ.succ) t := by
  rw [real_power_polynomial_cons (n+1),real_power_polynomial_cons n]
  ring








end DerivativeChainContinuation

theorem solution (n : ℕ) (c : Fin (n+2) → ℝ) (W : ℂ → ℂ) (M : ℝ)
    (hW : DifferentiableOn ℂ W (Metric.ball 0 2))
    (hnear : ∀ t : ℂ,‖t‖<2 → ‖W t-realPowerPolynomial c t‖≤M)
    (hreal : ∀ x : ℝ,|x|<2 → (W (x:ℂ)).im=0) :
    (∀ t,W t=(certifiedGraphAlpha W:ℂ)-(certifiedGraphSlope W:ℂ)*t+
      t^2*(realPowerPolynomial (fun i : Fin n => c i.succ.succ) t+
        certifiedGraphTail W (realPowerPolynomial c) t)) ∧
    |certifiedGraphAlpha W-c 0|≤M ∧ |certifiedGraphSlope W+c (0:Fin (n+1)).succ|≤M ∧
    DifferentiableOn ℂ (certifiedGraphTail W (realPowerPolynomial c)) (Metric.ball 0 2) ∧
    (∀ t : ℂ,‖t‖<2 → ‖certifiedGraphTail W (realPowerPolynomial c) t‖≤M) ∧
    (∀ x : ℝ,|x|<2 → (certifiedGraphTail W (realPowerPolynomial c) (x:ℂ)).im=0) := by
  apply certified_inverse_graph W (realPowerPolynomial c)
    (realPowerPolynomial (fun i : Fin n => c i.succ.succ))
    (c 0) (c (0:Fin (n+1)).succ) M hW
  · unfold realPowerPolynomial; fun_prop
  · unfold realPowerPolynomial; fun_prop
  · exact real_power_polynomial_split n c
  · exact hnear
  · exact hreal
  · intro x
    unfold realPowerPolynomial
    simp [← Complex.ofReal_pow]
