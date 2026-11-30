-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LC.NullS.mom_sum
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T17:56:53.613453+00:00
-- url     : https://prove2.me/submissions/63c84660-877c-4e16-8b8d-42e18438e3b6

import Definitions.hex_9b.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_NullOperatorEvaluation
import Definitions.hex_23.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_PolyExpBound
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC PositivityTheory.Rg.Sw.LC.NullS
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
variable {m n : ℕ}

lemma int1 (c : ℝ) (hc : 0 < c) (e : ℕ) :
    Integrable (fun z : ℂ => ‖z‖ ^ e * Real.exp (-(c * ‖z‖ ^ 2))) := by
  have hg : Integrable (fun z : ℂ => Real.exp (-(c/2) * ‖z‖ ^ 2)) := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := ((c/2 : ℝ) : ℂ))
      (by simp; linarith) 0 0
    refine h.norm.congr (Filter.Eventually.of_forall fun z => ?_)
    simp [Complex.norm_exp, ← Complex.ofReal_pow]
  refine (hg.const_mul (e.factorial * Real.exp (1/(2*c)))).mono' (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖z‖ ^ e ≤ e.factorial * Real.exp ‖z‖ := by
    have := Real.pow_div_factorial_le_exp _ (norm_nonneg z) e
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have h2 : ‖z‖ ≤ 1/(2*c) + c/2 * ‖z‖^2 := by
    have h3 : 1/(2*c) + c/2 * ‖z‖^2 - ‖z‖ = (c*‖z‖ - 1)^2/(2*c) := by field_simp; ring
    have : 0 ≤ (c*‖z‖ - 1)^2/(2*c) := by positivity
    linarith
  calc ‖z‖ ^ e * Real.exp (-(c * ‖z‖ ^ 2)) ≤ (e.factorial * Real.exp ‖z‖) * Real.exp (-(c * ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ e.factorial * Real.exp (1/(2*c)) * Real.exp (-(c/2) * ‖z‖ ^ 2) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith

lemma intmono {m n : ℕ} (c : ℝ) (hc : 0 < c) (d : Fin m × Fin n × Bool →₀ ℕ) :
    Integrable (fun x : Fin m → Fin n → ℂ => ∏ a, ∏ i, ‖x a i‖ ^ (d (a,i,true) + d (a,i,false)) * Real.exp (-(c * ‖x a i‖ ^ 2))) := by
  refine MeasureTheory.Integrable.fintype_prod (f := fun a (y : Fin n → ℂ) => ∏ i, ‖y i‖ ^ (d (a,i,true) + d (a,i,false)) * Real.exp (-(c * ‖y i‖ ^ 2))) fun a => ?_
  exact MeasureTheory.Integrable.fintype_prod (f := fun i (z : ℂ) => ‖z‖ ^ (d (a,i,true) + d (a,i,false)) * Real.exp (-(c * ‖z‖ ^ 2))) fun i => int1 c hc _

lemma integ {m n : ℕ} (c : ℝ) (hc : 0 < c) (P : PX m n) :
    Integrable (fun x : Fin m → Fin n → ℂ => evX P x * gs c x) := by
  have key : ∀ (d : Fin m × Fin n × Bool →₀ ℕ) (a : ℂ),
      Integrable (fun x : Fin m → Fin n → ℂ => evX (monomial d a) x * gs c x) := by
    intro d a
    have hcont : Continuous (fun x : Fin m → Fin n → ℂ => evX (monomial d a) x * gs c x) := by
      unfold evX gs
      refine Continuous.mul ?_ (by fun_prop)
      simp only [eval_monomial, Finsupp.prod]
      refine continuous_const.mul (continuous_finsetProd _ fun k _ => Continuous.pow ?_ _)
      split <;> fun_prop
    refine ((intmono c hc d).const_mul ‖a‖).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => le_of_eq ?_)
    rw [norm_mul]
    unfold evX gs
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), norm_mul, norm_prod, Complex.norm_exp, mul_assoc]
    congr 1
    have e1 : ∀ k : Fin m × Fin n × Bool, ‖(if k.2.2 then star (x k.1 k.2.1) else x k.1 k.2.1) ^ d k‖ = ‖x k.1 k.2.1‖ ^ d k := by
      intro k; rw [norm_pow]; split <;> simp
    simp only [e1]
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_prod_type, Fintype.prod_bool, Finset.prod_mul_distrib, ← pow_add, ← Real.exp_sum]
    congr 2
    simp [Finset.mul_sum, ← Complex.ofReal_pow, ← Complex.ofReal_sum]
  have : (fun x : Fin m → Fin n → ℂ => evX P x * gs c x) = fun x => ∑ d ∈ P.support, evX (monomial d (P.coeff d)) x * gs c x := by
    funext x
    rw [← Finset.sum_mul]
    congr 1
    unfold evX
    rw [← map_sum, ← P.as_sum]
  rw [this]
  exact integrable_finsetSum _ fun d _ => key d _

lemma madd {m n : ℕ} (c : ℝ) (hc : 0 < c) (P Q : PX m n) : mom c (P + Q) = mom c P + mom c Q := by
  unfold mom
  rw [← integral_add (integ c hc P) (integ c hc Q)]
  congr 1; funext x; simp [evX, add_mul]

lemma msub {m n : ℕ} (c : ℝ) (hc : 0 < c) (P Q : PX m n) : mom c (P - Q) = mom c P - mom c Q := by
  unfold mom
  rw [← integral_sub (integ c hc P) (integ c hc Q)]
  congr 1; funext x; simp [evX, sub_mul]

theorem _root_.solution (c : ℝ) (hc : 0 < c) {ι : Type*} (s : Finset ι) (f : ι → PX m n) :
    mom c (∑ i ∈ s, f i) = ∑ i ∈ s, mom c (f i)  := by
  unfold mom
  rw [← integral_finsetSum _ (fun i _ => integ c hc (f i))]
  congr 1; funext x; simp [evX, Finset.sum_mul]
