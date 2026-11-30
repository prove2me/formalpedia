-- Prove2me | solution 1 for DirichletTransform.analyticAt_carlsonAssociatedRecurrencePolynomial_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:37.85505+00:00
-- url     : https://prove2.me/submissions/fdd8b764-2b83-44a1-93ee-b71b74d2094f

module
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {a a' : E → ℂ} {b : E → ι → ℂ}
    (ha : AnalyticAt ℂ a x) (ha' : AnalyticAt ℂ a' x)
    (hb : ∀ i, AnalyticAt ℂ (fun y ↦ b y i) x) (n : ℕ) (z : ι → ℂ) :
    AnalyticAt ℂ (fun y ↦ (carlsonAssociatedRecurrencePolynomial n
      (a y) (a' y) (b y)).eval z) x := by
  have hp (m : ℕ) {f : E → ℂ} (hf : AnalyticAt ℂ f x) :
      AnalyticAt ℂ (fun y ↦ (ascPochhammer ℂ m).eval (f y)) x :=
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (ascPochhammer ℂ m))
      (f x) (Set.mem_univ _)).comp_of_eq hf rfl
  simp only [carlsonAssociatedRecurrencePolynomial]
  split_ifs
  · simp only [MvPolynomial.eval_C]
    exact hp _ ((ha'.sub analyticAt_const).add analyticAt_const)
  · simp only [map_mul, MvPolynomial.eval_C]
    exact (hp _ (ha.add analyticAt_const)).neg.mul analyticAt_const
  · simp only [map_mul, map_sub, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine ((hp _ (ha.add analyticAt_const)).mul
      (hp _ ((ha'.sub analyticAt_const).add analyticAt_const))).mul ?_
    refine ((ha.add analyticAt_const).mul analyticAt_const).sub ?_
    exact Finset.analyticAt_fun_sum _ (fun i _ ↦
      ((hb i).mul analyticAt_const).mul analyticAt_const)
end DirichletTransform
