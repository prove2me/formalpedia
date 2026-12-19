-- Prove2me | solution 1 for DerivativeChainContinuation.sixth9_selected_corrections
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T14:15:41.218445+00:00
-- url     : https://prove2.me/submissions/21dd12ca-15c7-46e0-9bbc-ae44d6c1c232

import Mathlib
import Definitions.hex_01.hex_1d.Def_DerivativeChainContinuation_CertifiedInverseGraph
import Definitions.hex_78.hex_54.Def_DerivativeChainContinuation_CertifiedPolynomialGraph
import Definitions.hex_89.hex_b4.Def_DerivativeChainContinuation_Sixth9CentreSeparation
import Definitions.hex_00.hex_42.Def_DerivativeChainContinuation_Sixth9CertifiedGraphs
import Definitions.hex_af.hex_36.Def_DerivativeChainContinuation_Sixth9CompleteInverse
import Definitions.hex_73.hex_cc.Def_DerivativeChainContinuation_Sixth9FastThreeData
import Definitions.hex_71.hex_c0.Def_DerivativeChainContinuation_Sixth9FastTwoData
import Definitions.hex_a1.hex_3a.Def_DerivativeChainContinuation_Sixth9GraphCoefficientDefs
import Definitions.hex_08.hex_5e.Def_DerivativeChainContinuation_Sixth9InversePolynomial
import Definitions.hex_0f.hex_b5.Def_DerivativeChainContinuation_Sixth9PData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_6f.hex_77.Thm_DerivativeChainContinuation_certified_polynomial_graph
import Theorems.hex_b4.hex_f4.Thm_DerivativeChainContinuation_certified_polynomial_signed_bounds
import Theorems.hex_b3.hex_c2.Thm_DerivativeChainContinuation_certified_polynomial_weighted_corrections
import Theorems.hex_b9.hex_be.Thm_DerivativeChainContinuation_sixth9_polynomial_error_budgets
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

 

theorem sixth9_inverse_norm (z : ℂ) (hx : 0<z.re) (hX : 3/5≤z.re^2) : ‖z⁻¹‖^2≤5/3 := by
  rw [norm_inv,inv_pow,Complex.sq_norm,Complex.normSq_apply]
  apply (inv_le_comm₀ (by nlinarith [sq_nonneg z.im]) (by norm_num)).mpr
  norm_num
  nlinarith [sq_nonneg z.im]






end DerivativeChainContinuation


set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators











theorem real_power_polynomial_pad25 (c : Fin 25 → ℝ) (t : ℂ) :
    realPowerPolynomial (fun i : Fin 32 => if h : i.val<25 then c ⟨i.val,h⟩ else 0) t=
      realPowerPolynomial c t := by
  calc
    _=(∑ i : Fin (25+7),((if h : i.val<25 then c ⟨i.val,h⟩ else 0):ℂ)*t^i.val) := by
      unfold realPowerPolynomial
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val<25 <;> simp [hi]
    _=realPowerPolynomial c t := padded_real_power_sum 25 7 c t

theorem sixth9_centres_are_polynomials (i : Fin 3) (t : ℂ) :
    realPowerPolynomial (sixth9InverseCoefficients i) t=sixth9InverseCentres i t := by
  fin_cases i
  · rfl
  · change realPowerPolynomial (fun i : Fin 32 => if h : i.val<25 then sixth9FastTwoPCoeffs ⟨i.val,h⟩ else 0) t=
      realPowerPolynomial sixth9FastTwoPCoeffs t
    exact real_power_polynomial_pad25 sixth9FastTwoPCoeffs t
  · change realPowerPolynomial (fun i : Fin 32 => if h : i.val<25 then sixth9FastThreePCoeffs ⟨i.val,h⟩ else 0) t=
      realPowerPolynomial sixth9FastThreePCoeffs t
    exact real_power_polynomial_pad25 sixth9FastThreePCoeffs t



end DerivativeChainContinuation


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation






 theorem sixth9_branch_certificate (i : Fin 3) :
    (∀ t,sixth9InverseBranches i t=(sixth9Alpha i:ℂ)-(sixth9Slope i:ℂ)*t+
      t^2*(realPowerPolynomial (fun k : Fin 30 => sixth9InverseCoefficients i k.succ.succ) t+
        certifiedGraphTail (sixth9InverseBranches i) (realPowerPolynomial (sixth9InverseCoefficients i)) t)) ∧
    |sixth9Alpha i-sixth9InverseCoefficients i 0|≤1/100000000 ∧
    |sixth9Slope i+sixth9InverseCoefficients i 1|≤1/100000000 ∧
    DifferentiableOn ℂ (certifiedGraphTail (sixth9InverseBranches i)
      (realPowerPolynomial (sixth9InverseCoefficients i))) (Metric.ball 0 2) ∧
    (∀ t : ℂ,‖t‖<2 → ‖certifiedGraphTail (sixth9InverseBranches i)
      (realPowerPolynomial (sixth9InverseCoefficients i)) t‖≤1/100000000) ∧
    (∀ x : ℝ,|x|<2 → (certifiedGraphTail (sixth9InverseBranches i)
      (realPowerPolynomial (sixth9InverseCoefficients i)) (x:ℂ)).im=0) := by
  have hf:=Classical.choose_spec sixth9_complete_validated_inverse
  apply certified_polynomial_graph 30 (sixth9InverseCoefficients i) (sixth9InverseBranches i)
    (1/100000000) (hf.2.1 i)
  · intro t ht
    rw [sixth9_centres_are_polynomials]
    exact (hf.1 i t ht.le).1
  · intro x hx
    exact hf.2.2.1 i x hx.le






end DerivativeChainContinuation


set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators






theorem sixth9_selected_positive_correction :
    0<sixth9InverseCoefficients 0 2-sixth9PolynomialDelta 0-28*(1/100000000) := by
  change (0:ℝ)<(19677513678588942162870295217646800513/340282366920938463463374607431768211456)-(29/1000)-28*(1/100000000)
  norm_num


theorem sixth9_selected_weighted_A :
    (∑ i : Fin 30,|sixth9InverseCoefficients 0 i.succ.succ| *((3/5:ℝ)⁻¹)^(i.val+1))+
      28*(1/100000000)/(3/5)≤11/100 := by
  change (∑ k : Fin 30,|sixth9PCoeffs k.succ.succ| *((3/5:ℝ)⁻¹)^(k.val+1))+28*(1/100000000)/(3/5)≤(11/100)
  have hs : (∑ k : Fin 30,|sixth9PCoeffs k.succ.succ| *((3/5:ℝ)⁻¹)^(k.val+1))≤(1099/10000) := by
    let weights : Fin 30 → ℝ := ![(27128096363627/281474976710656),(345684369637/35184372088832),(2163982811/1099511627776),(183250403879/281474976710656),(7879312829/35184372088832),(660872613/8796093022208),(6979676655/281474976710656),(2273112799/281474976710656),(730470039/281474976710656),(28945279/35184372088832),(72395651/281474976710656),(697327/8796093022208),(1694419/70368744177664),(2027339/281474976710656),(149187/70368744177664),(172693/281474976710656),(49081/281474976710656),(13683/281474976710656),(3737/281474976710656),(999/281474976710656),(261/281474976710656),(67/281474976710656),(17/281474976710656),(5/281474976710656),(1/140737488355328),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656)]
    have ht (k : Fin 30) : |sixth9PCoeffs k.succ.succ| *((3/5:ℝ)⁻¹)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth9PCoeffs]
    calc
      _≤∑ k : Fin 30,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(1099/10000) := by norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,Fin.sum_univ_succ]
  linarith




end DerivativeChainContinuation

theorem solution (z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 3/5≤z.re^2) :
    0<(sixth9Remainder 0 z).re/z.re ∧ (sixth9Remainder 0 z).im/z.im<0 ∧
      0≤(3*((sixth9Remainder 0 z).re/z.re)-(sixth9Remainder 0 z).im/z.im)/2 ∧
      (sixth9Remainder 0 z).re/z.re≤11/100 := by
  have hc:=sixth9_branch_certificate 0
  obtain ⟨hAlo,_,_,hBhi⟩:=certified_polynomial_signed_bounds 29 (sixth9InverseCoefficients 0)
    (sixth9InverseBranches 0) (1/100000000) (sixth9PolynomialDelta 0)
    hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 (sixth9_polynomial_error_budgets 0)
    z hx hy (sixth9_inverse_norm z hx hX)
  have hpos:=sixth9_selected_positive_correction
  have hUp : 0<z.re^2+z.im^2 := by positivity
  have hnum : 0<sixth9InverseCoefficients 0 2-(sixth9PolynomialDelta 0+28*(1/100000000)) := by linarith
  have hA : 0<(sixth9Remainder 0 z).re/z.re := lt_of_lt_of_le (div_pos hnum hUp) hAlo
  have hB : (sixth9Remainder 0 z).im/z.im<0 := lt_of_le_of_lt hBhi (div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hUp)
  have hweighted:=(certified_polynomial_weighted_corrections 30 (sixth9InverseCoefficients 0)
    (sixth9InverseBranches 0) (1/100000000) (3/5) (by norm_num) le_rfl
    hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 z hx hy hX).1
  exact ⟨hA,hB,by linarith,hweighted.trans sixth9_selected_weighted_A⟩
