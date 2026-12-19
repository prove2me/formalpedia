-- Prove2me | solution 1 for DerivativeChainContinuation.sixth11_selected_corrections
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T14:29:08.078949+00:00
-- url     : https://prove2.me/submissions/4ea2e127-ab88-4bc4-bf2b-4f3b9f754c8e

import Mathlib
import Definitions.hex_01.hex_1d.Def_DerivativeChainContinuation_CertifiedInverseGraph
import Definitions.hex_78.hex_54.Def_DerivativeChainContinuation_CertifiedPolynomialGraph
import Definitions.hex_bc.hex_2b.Def_DerivativeChainContinuation_Sixth11CertifiedGraphs
import Definitions.hex_87.hex_57.Def_DerivativeChainContinuation_Sixth11CompleteInverse
import Definitions.hex_b0.hex_b9.Def_DerivativeChainContinuation_Sixth11GraphCoefficientDefs
import Definitions.hex_52.hex_25.Def_DerivativeChainContinuation_Sixth11InversePolynomial
import Definitions.hex_85.hex_45.Def_DerivativeChainContinuation_Sixth11OneData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_6f.hex_77.Thm_DerivativeChainContinuation_certified_polynomial_graph
import Theorems.hex_b4.hex_f4.Thm_DerivativeChainContinuation_certified_polynomial_signed_bounds
import Theorems.hex_b3.hex_c2.Thm_DerivativeChainContinuation_certified_polynomial_weighted_corrections
import Theorems.hex_60.hex_df.Thm_DerivativeChainContinuation_sixth11_polynomial_error_budgets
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
theorem sixth11_inverse_norm (z : ℂ) (hx : 0<z.re) (hX : 4/5≤z.re^2) : ‖z⁻¹‖^2≤5/4 := by
  rw [norm_inv,inv_pow,Complex.sq_norm,Complex.normSq_apply]
  apply (inv_le_comm₀ (by nlinarith [sq_nonneg z.im]) (by norm_num)).mpr
  norm_num
  nlinarith [sq_nonneg z.im]






end DerivativeChainContinuation


set_option autoImplicit false
namespace DerivativeChainContinuation








theorem sixth11_centres_are_polynomials (i : Fin 3) (t : ℂ) :
    realPowerPolynomial (sixth11InverseCoefficients i) t=sixth11InverseCentres i t := by
  fin_cases i <;> rfl
end DerivativeChainContinuation


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation






 theorem sixth11_branch_certificate (i : Fin 3) :
    (∀ t,sixth11InverseBranches i t=(sixth11Alpha i:ℂ)-(sixth11Slope i:ℂ)*t+
      t^2*(realPowerPolynomial (fun k : Fin 23 => sixth11InverseCoefficients i k.succ.succ) t+
        certifiedGraphTail (sixth11InverseBranches i) (realPowerPolynomial (sixth11InverseCoefficients i)) t)) ∧
    |sixth11Alpha i-sixth11InverseCoefficients i 0|≤1/100000000 ∧
    |sixth11Slope i+sixth11InverseCoefficients i 1|≤1/100000000 ∧
    DifferentiableOn ℂ (certifiedGraphTail (sixth11InverseBranches i)
      (realPowerPolynomial (sixth11InverseCoefficients i))) (Metric.ball 0 2) ∧
    (∀ t : ℂ,‖t‖<2 → ‖certifiedGraphTail (sixth11InverseBranches i)
      (realPowerPolynomial (sixth11InverseCoefficients i)) t‖≤1/100000000) ∧
    (∀ x : ℝ,|x|<2 → (certifiedGraphTail (sixth11InverseBranches i)
      (realPowerPolynomial (sixth11InverseCoefficients i)) (x:ℂ)).im=0) := by
  have hf:=Classical.choose_spec sixth11_complete_validated_inverse
  apply certified_polynomial_graph 23 (sixth11InverseCoefficients i) (sixth11InverseBranches i)
    (1/100000000) (hf.2.1 i)
  · intro t ht
    rw [sixth11_centres_are_polynomials]
    exact (hf.1 i t ht.le).1
  · intro x hx
    exact hf.2.2.1 i x hx.le






end DerivativeChainContinuation


set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators





theorem sixth11_selected_positive_correction :
    0<sixth11InverseCoefficients 0 2-sixth11PolynomialDelta 0-28*(1/100000000) := by
  change (0:ℝ)<(300744992746169667542884372827615945/10633823966279326983230456482242756608)-(3/500)-28*(1/100000000)
  norm_num

theorem sixth11_selected_weighted_A :
    (∑ k : Fin 23,|sixth11InverseCoefficients 0 k.succ.succ| *((4/5:ℝ)⁻¹)^(k.val+1))+28*(1/100000000)/(4/5)≤(81/2000) := by
  change (∑ k : Fin 23,|sixth11OnePCoeffs k.succ.succ| *((4/5:ℝ)⁻¹)^(k.val+1))+28*(1/100000000)/(4/5)≤(81/2000)
  have hs : (∑ k : Fin 23,|sixth11OnePCoeffs k.succ.succ| *((4/5:ℝ)⁻¹)^(k.val+1))≤(1/25) := by
    let weights : Fin 23 → ℝ := ![(4975408546441/140737488355328),(235718452369/140737488355328),(1116605529/281474976710656),(36762339/8796093022208),(382167/4398046511104),(4877577/281474976710656),(13163/17592186044416),(11689/140737488355328),(835/140737488355328),(115/281474976710656),(13/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656)]
    have ht (k : Fin 23) : |sixth11OnePCoeffs k.succ.succ| *((4/5:ℝ)⁻¹)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth11OnePCoeffs]
    calc
      _≤∑ k : Fin 23,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(1/25) := by norm_num [weights,Fin.sum_univ_succ]
  linarith


end DerivativeChainContinuation

theorem solution (z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 4/5≤z.re^2) :
    0<(sixth11Remainder 0 z).re/z.re ∧ (sixth11Remainder 0 z).im/z.im<0 ∧
      0≤(3*((sixth11Remainder 0 z).re/z.re)-(sixth11Remainder 0 z).im/z.im)/2 ∧
      (sixth11Remainder 0 z).re/z.re≤81/2000 := by
  have hc:=sixth11_branch_certificate 0
  obtain ⟨hAlo,_,_,hBhi⟩:=certified_polynomial_signed_bounds 22 (sixth11InverseCoefficients 0)
    (sixth11InverseBranches 0) (1/100000000) (sixth11PolynomialDelta 0)
    hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 (sixth11_polynomial_error_budgets 0)
    z hx hy (by linarith [sixth11_inverse_norm z hx hX])
  have hpos:=sixth11_selected_positive_correction
  have hUp : 0<z.re^2+z.im^2 := by positivity
  have hnum : 0<sixth11InverseCoefficients 0 2-(sixth11PolynomialDelta 0+28*(1/100000000)) := by linarith
  have hA : 0<(sixth11Remainder 0 z).re/z.re := lt_of_lt_of_le (div_pos hnum hUp) hAlo
  have hB : (sixth11Remainder 0 z).im/z.im<0 := lt_of_le_of_lt hBhi (div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hUp)
  have hweighted:=(certified_polynomial_weighted_corrections 23 (sixth11InverseCoefficients 0)
    (sixth11InverseBranches 0) (1/100000000) (4/5) (by norm_num) (by norm_num)
    hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 z hx hy hX).1
  exact ⟨hA,hB,by linarith,hweighted.trans sixth11_selected_weighted_A⟩
