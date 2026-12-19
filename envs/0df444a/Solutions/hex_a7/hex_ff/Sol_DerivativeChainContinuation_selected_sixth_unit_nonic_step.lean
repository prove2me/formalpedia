-- Prove2me | solution 1 for DerivativeChainContinuation.selected_sixth_unit_nonic_step
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T14:35:06.799605+00:00
-- url     : https://prove2.me/submissions/97687cb8-9912-42be-80b7-f42bc2f4f77f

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
import Definitions.hex_76.hex_32.Def_DerivativeChainContinuation_Sixth9Scalars
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_6f.hex_77.Thm_DerivativeChainContinuation_certified_polynomial_graph
import Theorems.hex_b3.hex_c2.Thm_DerivativeChainContinuation_certified_polynomial_weighted_corrections
import Theorems.hex_25.hex_46.Thm_DerivativeChainContinuation_sixth9_branch_correction_bounds
import Theorems.hex_e1.hex_74.Thm_DerivativeChainContinuation_sixth9_fast_scalar_gaps
import Theorems.hex_90.hex_57.Thm_DerivativeChainContinuation_sixth9_initial_coefficient_bounds
import Theorems.hex_0b.hex_ca.Thm_DerivativeChainContinuation_sixth9_inverse_positive_im
import Theorems.hex_89.hex_e7.Thm_DerivativeChainContinuation_sixth9_selected_corrections
import Theorems.hex_63.hex_e3.Thm_DerivativeChainPrivate_cubic_graph_coordinate_parts
import Theorems.hex_fc.hex_78.Thm_DerivativeChainPrivate_derivative_real_supporting_parent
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











theorem certified_polynomial_graph_at (n : ℕ) (c : Fin (n+2) → ℝ) (W : ℂ → ℂ)
    (hgraph : ∀ t,W t=(certifiedGraphAlpha W:ℂ)-(certifiedGraphSlope W:ℂ)*t+
      t^2*(realPowerPolynomial (fun i : Fin n => c i.succ.succ) t+
        certifiedGraphTail W (realPowerPolynomial c) t))
    (Γ z : ℂ) (hz : z≠0) (hvalue : W (z⁻¹^2)=Γ/z^3) :
    Γ/z=(certifiedGraphAlpha W:ℂ)*z^2-(certifiedGraphSlope W:ℂ)+
      certifiedPolynomialRemainder c W z/z := by
  have hh := hgraph (z⁻¹^2)
  rw [hvalue] at hh
  unfold certifiedPolynomialRemainder
  field_simp at hh ⊢
  linear_combination hh


end DerivativeChainContinuation



set_option autoImplicit false
namespace DerivativeChainPrivate

theorem fast_graph_northeast_impossible
    (α₀ α₁ b₀ b₁ A₁ B₀ B₁ Xmin K R I x y r v : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hxr : x ≤ r) (hyv : y ≤ v)
    (hR : 0 ≤ R) (hI : 0 ≤ I) (hX : Xmin ≤ x^2)
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα : 3*α₀ < 8*α₁/3)
    (hB₀ : B₀ ≤ 0) (hcorrection : -K ≤ B₁-A₁/3)
    (hgap : 2*b₁/3-b₀+K < (8*α₁/3-3*α₀)*Xmin)
    (hI₀ : I/y = α₀*(3*x^2-y^2)-b₀+B₀)
    (hR₁ : R/r = α₁*(r^2-3*v^2)-b₁+A₁)
    (hI₁ : I/v = α₁*(3*r^2-v^2)-b₁+B₁) : False := by
  have hr : 0 < r := lt_of_lt_of_le hx hxr
  have hv : 0 < v := lt_of_lt_of_le hy hyv
  have hcmp := div_le_div_of_nonneg_left hI hy hyv
  rw [hI₀,hI₁] at hcmp
  have hrr : x^2 ≤ r^2 := by nlinarith only [hx,hxr]
  have hmul := mul_le_mul_of_nonneg_left hrr hα₁
  have hyterm := mul_nonneg hα₀ (sq_nonneg y)
  have hreal : 0 ≤ α₁*(r^2-3*v^2)-b₁+A₁ := by rw [← hR₁]; positivity
  have hxmin := mul_le_mul_of_nonneg_left hX (show 0 ≤ 8*α₁/3-3*α₀ by linarith)
  nlinarith only [hcmp,hmul,hyterm,hreal,hxmin,hgap,hB₀,hcorrection]

end DerivativeChainPrivate

namespace DerivativeChainPrivate



end DerivativeChainPrivate

namespace DerivativeChainPrivate



end DerivativeChainPrivate

namespace DerivativeChainPrivate

theorem inverse_graph_large_slope_southeast_impossible
    (R x y r v α₀ α₁ b₀ b₁ A₀ A₁ W K₀ K₁ : ℝ)
    (hR : 0 ≤ R) (hx : 0 < x) (hv : 0 ≤ v) (hxr : x ≤ r) (hvy : v ≤ y)
    (hW : W ≤ x^2-3*y^2) (hα₁ : 0 ≤ α₁) (hα : α₀ < α₁)
    (hA₀ : A₀ ≤ K₀) (hA₁ : K₁ ≤ A₁)
    (hgap : b₁-b₀+K₀-K₁ < (α₁-α₀)*W)
    (hR₀ : R/x = α₀*(x^2-3*y^2)-b₀+A₀)
    (hR₁ : R/r = α₁*(r^2-3*v^2)-b₁+A₁) : False := by
  have hreal := div_le_div_of_nonneg_left hR hx hxr
  rw [hR₀,hR₁] at hreal
  have hsqx : x^2 ≤ r^2 := by nlinarith only [hx,hxr]
  have hsqy : v^2 ≤ y^2 := by nlinarith only [hv,hvy]
  have hdiff : 0 ≤ (r^2-3*v^2)-(x^2-3*y^2) := by linarith only [hsqx,hsqy]
  have hmul := mul_nonneg hα₁ hdiff
  have hprod := mul_le_mul_of_nonneg_left hW (sub_nonneg.mpr hα.le)
  nlinarith only [hreal,hmul,hprod,hgap,hA₀,hA₁]

end DerivativeChainPrivate


set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DerivativeChainContinuation
open Polynomial
 theorem sixth_unit_source_expansion (β : ℂ) :
    ((X^3-X-C β)^6 : Polynomial ℂ)=
      C (1)*X^18 +
      C (-6)*X^16 +
      C (-6*β)*X^15 +
      C (15)*X^14 +
      C (30*β)*X^13 +
      C (15*β^2 - 20)*X^12 +
      C (-60*β)*X^11 +
      C (15 - 60*β^2)*X^10 +
      C (-20*β^3 + 60*β)*X^9 +
      C (90*β^2 - 6)*X^8 +
      C (60*β^3 - 30*β)*X^7 +
      C (15*β^4 - 60*β^2 + 1)*X^6 +
      C (-60*β^3 + 6*β)*X^5 +
      C (-30*β^4 + 15*β^2)*X^4 +
      C (-6*β^5 + 20*β^3)*X^3 +
      C (15*β^4)*X^2 +
      C (6*β^5)*X^1 +
      C (β^6)*X^0 := by
  apply Polynomial.funext
  intro z
  simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_ofNat]
  ring

theorem sixth_unit_row9_inverse_identity (β z : ℂ) (hz : z ≠ 0) :
    (derivative^[9] ((X^3-X-C β)^6)).eval z =
      3628800*z^9*sixth9G ((z⁻¹)^2) (β/z^3) := by
  rw [sixth_unit_source_expansion]
  simp only [iterate_map_add,iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,
    eval_add,eval_mul,eval_C,eval_pow,eval_X]
  norm_num [Nat.descFactorial,sixth9G,sixth9G0,sixth9G1,sixth9G2]
  field_simp [hz]
  <;> ring


end DerivativeChainContinuation


set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DerivativeChainContinuation
open Polynomial

theorem sixth_unit_row9_leading_coefficient (Γ : ℂ) :
    (derivative^[9] ((X^3-X-C Γ)^6 : Polynomial ℂ)).coeff 9=17643225600 := by
  rw [sixth_unit_source_expansion]
  simp only [iterate_map_add,iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,
    coeff_add,coeff_C_mul]
  norm_num [Nat.descFactorial,coeff_X_pow,coeff_X,coeff_one]

theorem sixth_unit_row9_actual_parent (Γ w : ℂ)
    (hcritical : (derivative^[10] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval w=0) :
    ∃ z : ℂ,(derivative^[9] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval z=0 ∧ w.re≤z.re := by
  let p : Polynomial ℂ:=derivative^[9] ((X^3-X-C Γ)^6)
  have hc : p.coeff 9≠0 := by
    change (derivative^[9] ((X^3-X-C Γ)^6 : Polynomial ℂ)).coeff 9≠0
    rw [sixth_unit_row9_leading_coefficient]
    norm_num
  have hd : 0<p.natDegree := lt_of_lt_of_le (by norm_num : (0:ℕ)<9) (le_natDegree_of_ne_zero hc)
  apply DerivativeChainPrivate.derivative_real_supporting_parent p hd w
  simpa only [p,Function.iterate_succ_apply'] using hcritical

theorem sixth_unit_row9_inverse_of_actual (Γ z : ℂ) (hz : z≠0)
    (hroot : (derivative^[9] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval z=0) :
    sixth9G (z⁻¹^2) (Γ/z^3)=0 := by
  rw [sixth_unit_row9_inverse_identity Γ z hz] at hroot
  have hn : (3628800:ℂ)*z^9≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hz)
  exact (mul_eq_zero.mp hroot).resolve_left hn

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

theorem sixth9_branch_scalar_bounds (i : Fin 3) :
    sixth9AlphaLower i<sixth9Alpha i ∧ sixth9Alpha i<sixth9AlphaUpper i ∧
    sixth9SlopeLower i<sixth9Slope i ∧ sixth9Slope i<sixth9SlopeUpper i := by
  obtain ⟨ha,hA,hb,hB⟩:=sixth9_initial_coefficient_bounds i
  have hα:=abs_le.mp (sixth9_branch_certificate i).2.1
  have hb':=abs_le.mp (sixth9_branch_certificate i).2.2.1
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem sixth9_branch_graph (i : Fin 3) (Γ z : ℂ) (hz : z≠0)
    (hv : sixth9InverseBranches i (z⁻¹^2)=Γ/z^3) :
    Γ/z=(sixth9Alpha i:ℂ)*z^2-(sixth9Slope i:ℂ)+sixth9Remainder i z/z :=
  certified_polynomial_graph_at 30 (sixth9InverseCoefficients i) (sixth9InverseBranches i)
    (sixth9_branch_certificate i).1 Γ z hz hv

theorem sixth9_branch_cover (t v : ℂ) (ht : ‖t‖≤2) (hv : sixth9G t v=0) :
    ∃ i,v=sixth9InverseBranches i t :=
  (Classical.choose_spec sixth9_complete_validated_inverse).2.2.2 t v ht hv
end DerivativeChainContinuation


set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators












theorem sixth9_selected_weighted_C :
    (∑ i : Fin 30,|sixth9InverseCoefficients 0 i.succ.succ| *(i.val+2:ℝ)*((7/10:ℝ)⁻¹)^(i.val+1))+
      56*(1/100000000)/(7/10)≤39/200 := by
  change (∑ k : Fin 30,|sixth9PCoeffs k.succ.succ| *(k.val+2:ℝ)*((7/10:ℝ)⁻¹)^(k.val+1))+56*(1/100000000)/(7/10)≤(39/200)
  have hs : (∑ k : Fin 30,|sixth9PCoeffs k.succ.succ| *(k.val+2:ℝ)*((7/10:ℝ)⁻¹)^(k.val+1))≤(3899/20000) := by
    let weights : Fin 30 → ℝ := ![(46505308051931/281474976710656),(6095332558497/281474976710656),(348861788679/70368744177664),(247285009815/140737488355328),(174982909191/281474976710656),(58706344035/281474976710656),(18980067965/281474976710656),(1490147259/70368744177664),(912118585/140737488355328),(272623017/140737488355328),(79698297/140737488355328),(11405343/70368744177664),(3197721/70368744177664),(3513683/281474976710656),(945603/281474976710656),(1947/2199023255552),(32141/140737488355328),(8107/140737488355328),(999/70368744177664),(961/281474976710656),(113/140737488355328),(13/70368744177664),(3/70368744177664),(3/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656)]
    have ht (k : Fin 30) : |sixth9PCoeffs k.succ.succ| *(k.val+2:ℝ)*((7/10:ℝ)⁻¹)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth9PCoeffs]
    calc
      _≤∑ k : Fin 30,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(3899/20000) := by norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,Fin.sum_univ_succ]
  linarith

end DerivativeChainContinuation


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation

 

theorem sixth9_inverse_norm (z : ℂ) (hx : 0<z.re) (hX : 3/5≤z.re^2) : ‖z⁻¹‖^2≤5/3 := by
  rw [norm_inv,inv_pow,Complex.sq_norm,Complex.normSq_apply]
  apply (inv_le_comm₀ (by nlinarith [sq_nonneg z.im]) (by norm_num)).mpr
  norm_num
  nlinarith [sq_nonneg z.im]





theorem sixth9_selected_C_bound (z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 7/10≤z.re^2) :
    (3*((sixth9Remainder 0 z).re/z.re)-(sixth9Remainder 0 z).im/z.im)/2≤39/200 := by
  have hc:=sixth9_branch_certificate 0
  exact (certified_polynomial_weighted_corrections 30 (sixth9InverseCoefficients 0)
    (sixth9InverseBranches 0) (1/100000000) (7/10) (by norm_num) (by norm_num)
    hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 z hx hy hX).2.trans sixth9_selected_weighted_C
end DerivativeChainContinuation


set_option autoImplicit false
namespace DerivativeChainContinuation




theorem sixth_unit_octic_scalar_bounds :
    2886/1000<sixthUnitOcticAlpha ∧ sixthUnitOcticAlpha<2887/1000 ∧
    1933/1000<sixthUnitOcticSlope ∧ sixthUnitOcticSlope<1934/1000 := by
  have hs:=Real.sq_sqrt (by norm_num : (0:ℝ)≤429)
  have hp:=Real.sqrt_nonneg 429
  dsimp [sixthUnitOcticAlpha,sixthUnitOcticSlope]
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

theorem sixth9_selected_scalar_gaps :
    0<sixth9Alpha 0 ∧ sixth9Alpha 0<sixthUnitOcticAlpha ∧
    73/250<sixthUnitOcticSlope-sixth9Slope 0 ∧
    11/100<sixth9Slope 0-(7/10)*sixth9Alpha 0 := by
  have hi:=sixth_unit_octic_scalar_bounds
  have ho:=sixth9_branch_scalar_bounds 0
  norm_num [sixth9AlphaLower,sixth9AlphaUpper,sixth9SlopeLower,sixth9SlopeUpper] at ho
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩


end DerivativeChainContinuation


open Polynomial DerivativeChainPrivate
set_option autoImplicit false



set_option autoImplicit false

namespace DerivativeChainPrivate









end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate
open Polynomial





end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate
open Polynomial









end DerivativeChainPrivate



set_option autoImplicit false
open scoped BigOperators

namespace DerivativeChainPrivate













end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Topology
open scoped BigOperators
namespace DerivativeChainPrivate







end DerivativeChainPrivate



set_option autoImplicit false
open scoped BigOperators
namespace DerivativeChainPrivate





end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate





end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate
open Polynomial







end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate
open Polynomial





end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate





end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate

theorem inverse_graph_southeast_impossible
    (α₀ α₁ b₀ b₁ A₀ A₁ B₀ B₁ K R I x y r v : ℝ)
    (hα₁ : 0 < α₁) (hα : α₁ < α₀)
    (hx : 0 < x) (hv : 0 < v) (hxr : x ≤ r) (hvy : v ≤ y)
    (hR : 0 ≤ R) (hI : 0 ≤ I)
    (hC₀ : (3 * A₀ - B₀) / 2 ≤ K) (hC₁ : 0 ≤ (3 * A₁ - B₁) / 2)
    (hgap : K < b₀ - b₁)
    (hR₀ : R / x = α₀ * (x ^ 2 - 3 * y ^ 2) - b₀ + A₀)
    (hI₀ : I / y = α₀ * (3 * x ^ 2 - y ^ 2) - b₀ + B₀)
    (hR₁ : R / r = α₁ * (r ^ 2 - 3 * v ^ 2) - b₁ + A₁)
    (hI₁ : I / v = α₁ * (3 * r ^ 2 - v ^ 2) - b₁ + B₁) : False := by
  have hreal := div_le_div_of_nonneg_left hR hx hxr
  have himag := div_le_div_of_nonneg_left hI hv hvy
  rw [hR₀, hR₁] at hreal
  rw [hI₀, hI₁] at himag
  have hsq : v ^ 2 ≤ y ^ 2 := by nlinarith only [hv, hvy]
  have hterm₀ := mul_nonneg (sub_pos.mpr hα).le (sq_nonneg y)
  have hterm₁ := mul_nonneg hα₁.le (sub_nonneg.mpr hsq)
  nlinarith only [hreal, himag, hterm₀, hterm₁, hC₀, hC₁, hgap]



end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate





end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate





end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate











end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate
open Polynomial



end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial



end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial



end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate



end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate



end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate





end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate





end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate







end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate



end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate



end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial



end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial



end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial



end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial









end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate
open Polynomial







end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial



end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial



end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Topology
namespace DerivativeChainPrivate



end DerivativeChainPrivate



set_option autoImplicit false
open Filter Topology
namespace DerivativeChainPrivate
open Polynomial











end DerivativeChainPrivate



set_option autoImplicit false
namespace DerivativeChainPrivate









end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Topology
namespace DerivativeChainPrivate
open Polynomial



end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainPrivate
open Polynomial



end DerivativeChainPrivate



theorem solution (Γ w E : ℂ) (hR : 0≤Γ.re) (hI : 0<Γ.im)
    (hwx : 0<w.re) (hwy : 0<w.im) (hwX : 3/5≤w.re^2)
    (hwroot : (derivative^[10] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval w=0)
    (hwinv : Γ/w=(sixthUnitOcticAlpha:ℂ)*w^2-(sixthUnitOcticSlope:ℂ)+E/w)
    (hwA : E.re/w.re≤18/125) (hwB : E.im/w.im≤0)
    (hwC : (3*(E.re/w.re)-E.im/w.im)/2≤73/250)
    (hwW : 3/5≤w.re^2-3*w.im^2) :
    ∃ z : ℂ,(derivative^[9] ((X^3-X-C Γ)^6 : Polynomial ℂ)).eval z=0 ∧
      w.re≤z.re ∧ w.im≤z.im ∧ 0<z.im ∧ 7/10<z.re^2 ∧
      Γ/z=(sixth9Alpha 0:ℂ)*z^2-(sixth9Slope 0:ℂ)+sixth9Remainder 0 z/z ∧
      0<(sixth9Remainder 0 z).re/z.re ∧ (sixth9Remainder 0 z).re/z.re≤11/100 ∧
      (sixth9Remainder 0 z).im/z.im<0 ∧
      0≤(3*((sixth9Remainder 0 z).re/z.re)-(sixth9Remainder 0 z).im/z.im)/2 ∧
      (3*((sixth9Remainder 0 z).re/z.re)-(sixth9Remainder 0 z).im/z.im)/2≤39/200 ∧
      7/10≤z.re^2-3*z.im^2 := by
  have hw : w≠0 := by intro he; simp [he] at hwx
  obtain ⟨hr0,hi0,_⟩:=cubic_graph_coordinate_parts Γ w E sixthUnitOcticAlpha sixthUnitOcticSlope hw hwinv
  have hR0 : Γ.re/w.re=sixthUnitOcticAlpha*(w.re^2-3*w.im^2)-sixthUnitOcticSlope+E.re/w.re := by
    rw [hr0]; field_simp
  have hI0 : Γ.im/w.im=sixthUnitOcticAlpha*(3*w.re^2-w.im^2)-sixthUnitOcticSlope+E.im/w.im := by
    rw [hi0]; field_simp
  obtain ⟨z,hzroot,hxz⟩:=sixth_unit_row9_actual_parent Γ w hwroot
  have hx : 0<z.re := lt_of_lt_of_le hwx hxz
  have hX : 3/5≤z.re^2 := by nlinarith only [hwX,hwx,hxz]
  have hz : z≠0 := by intro he; simp [he] at hx
  have hG:=sixth_unit_row9_inverse_of_actual Γ z hz hzroot
  have hy:=sixth9_inverse_positive_im Γ z hR hI hx hX hG
  have ht : ‖z⁻¹^2‖≤2 := by rw [norm_pow]; linarith [sixth9_inverse_norm z hx hX]
  obtain ⟨i,hi⟩:=sixth9_branch_cover (z⁻¹^2) (Γ/z^3) ht hG
  have hgraph:=sixth9_branch_graph i Γ z hz hi.symm
  obtain ⟨hr1,hi1,_⟩:=cubic_graph_coordinate_parts Γ z (sixth9Remainder i z) (sixth9Alpha i) (sixth9Slope i) hz hgraph
  have hR1 : Γ.re/z.re=sixth9Alpha i*(z.re^2-3*z.im^2)-sixth9Slope i+(sixth9Remainder i z).re/z.re := by
    rw [hr1]; field_simp
  have hI1 : Γ.im/z.im=sixth9Alpha i*(3*z.re^2-z.im^2)-sixth9Slope i+(sixth9Remainder i z).im/z.im := by
    rw [hi1]; field_simp
  have hselected : i=0 := by
    by_contra hne
    obtain ⟨hα,hαdiff,h3gap,hSE,hNE⟩:=sixth9_fast_scalar_gaps i hne
    obtain ⟨hA,hB⟩:=sixth9_branch_correction_bounds i z hx hy hX
    have hα0 : 0≤ sixthUnitOcticAlpha := by linarith [sixth_unit_octic_scalar_bounds.1]
    by_cases hvy : z.im≤w.im
    · apply inverse_graph_large_slope_southeast_impossible Γ.re w.re w.im z.re z.im
        sixthUnitOcticAlpha (sixth9Alpha i) sixthUnitOcticSlope (sixth9Slope i)
        (E.re/w.re) ((sixth9Remainder i z).re/z.re) (3/5) (18/125) (-sixth9CorrectionBudget i)
        hR hwx hy.le hxz hvy hwW hα hαdiff hwA (abs_le.mp hA).1
        (by linarith) hR0 hR1
    · apply fast_graph_northeast_impossible sixthUnitOcticAlpha (sixth9Alpha i) sixthUnitOcticSlope (sixth9Slope i)
        ((sixth9Remainder i z).re/z.re) (E.im/w.im) ((sixth9Remainder i z).im/z.im)
        (3/5) (4*sixth9CorrectionBudget i/3) Γ.re Γ.im w.re w.im z.re z.im
        hwx hwy hxz (le_of_not_ge hvy) hR hI.le hwX hα0 hα h3gap hwB
        (by linarith [(abs_le.mp hA).2,(abs_le.mp hB).1]) hNE hI0 hR1 hI1
  subst i
  obtain ⟨hApos,hBneg,hCpos,hAhi⟩:=sixth9_selected_corrections z hx hy hX
  obtain ⟨hαpos,hαdiff,hgap,hloc⟩:=sixth9_selected_scalar_gaps
  have hiy : w.im≤z.im := by
    by_contra hn
    exact inverse_graph_southeast_impossible sixthUnitOcticAlpha (sixth9Alpha 0) sixthUnitOcticSlope (sixth9Slope 0)
      (E.re/w.re) ((sixth9Remainder 0 z).re/z.re) (E.im/w.im) ((sixth9Remainder 0 z).im/z.im)
      (73/250) Γ.re Γ.im w.re w.im z.re z.im hαpos hαdiff hwx hy hxz (le_of_not_ge hn)
      hR hI.le hwC hCpos hgap hR0 hI0 hR1 hI1
  have hnonneg : 0≤ sixth9Alpha 0*(z.re^2-3*z.im^2)-sixth9Slope 0+(sixth9Remainder 0 z).re/z.re := by
    rw [←hR1]
    exact div_nonneg hR hx.le
  have hW : 7/10<z.re^2-3*z.im^2 := by
    by_contra hn
    have hm:=mul_le_mul_of_nonneg_left (le_of_not_gt hn) hαpos.le
    linarith
  have hlocX : 7/10<z.re^2 := by nlinarith [sq_nonneg z.im]
  exact ⟨z,hzroot,hxz,hiy,hy,hlocX,hgraph,hApos,hAhi,hBneg,hCpos,
    sixth9_selected_C_bound z hx hy hlocX.le,hW.le⟩
