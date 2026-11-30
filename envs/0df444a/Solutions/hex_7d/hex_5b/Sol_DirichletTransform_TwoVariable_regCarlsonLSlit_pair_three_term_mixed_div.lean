-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regCarlsonLSlit_pair_three_term_mixed_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:00:36.274334+00:00
-- url     : https://prove2.me/submissions/8284c8db-8443-4655-a719-10d96f57b8fa

module
public import Definitions.hex_e6.hex_da.Def_Carlson_TwoVariable_R_Associated
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_f5.hex_9f.Def_Carlson_TwoVariable_L_Associated
public import Theorems.hex_a1.hex_c3.Thm_DirichletTransform_TwoVariable_regCarlsonLSlit_pair_three_term_mixed

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t u v : ℂ) {x y : ℂ}
    (hz : pair x y ∈ carlsonRSlitDomain) (ht : t ≠ 0) (ht₁ : t + 1 ≠ 0) :
    (u + v + t) * regCarlsonLSlit (t + 1) (pair u v) (pair x y) -
      ((u + t) * x + (v + t) * y) * regCarlsonLSlit t (pair u v) (pair x y) +
      t * x * y * regCarlsonLSlit (t - 1) (pair u v) (pair x y) =
      (x - y) ^ 2 / (t * (t + 1)) * carlsonPartialDeriv 0
        (carlsonPartialDeriv 1 (regCarlsonRSlit (t + 1) (pair u v))) (pair x y) := by
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero ht ht₁), mul_comm]
  exact regCarlsonLSlit_pair_three_term_mixed t u v hz
end DirichletTransform.TwoVariable
