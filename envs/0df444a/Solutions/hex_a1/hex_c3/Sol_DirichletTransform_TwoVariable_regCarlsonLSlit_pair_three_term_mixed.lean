-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regCarlsonLSlit_pair_three_term_mixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:01:50.123117+00:00
-- url     : https://prove2.me/submissions/f03614a1-3ff1-4c1b-80b1-69b7b032296a

module
public import Definitions.hex_e6.hex_da.Def_Carlson_TwoVariable_R_Associated
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_f5.hex_9f.Def_Carlson_TwoVariable_L_Associated
public import Theorems.hex_03.hex_2a.Thm_DirichletTransform_TwoVariable_regCarlsonLSlit_pair_three_term_factored
public import Theorems.hex_fc.hex_24.Thm_DirichletTransform_TwoVariable_carlsonPartialDeriv_regCarlsonRSlit_pair_mixed


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t u v : ℂ) {x y : ℂ}
    (hz : pair x y ∈ carlsonRSlitDomain) :
    t * (t + 1) *
      ((u + v + t) * regCarlsonLSlit (t + 1) (pair u v) (pair x y) -
        ((u + t) * x + (v + t) * y) * regCarlsonLSlit t (pair u v) (pair x y) +
        t * x * y * regCarlsonLSlit (t - 1) (pair u v) (pair x y)) =
      (x - y) ^ 2 * carlsonPartialDeriv 0
        (carlsonPartialDeriv 1 (regCarlsonRSlit (t + 1) (pair u v))) (pair x y) := by
  rw [regCarlsonLSlit_pair_three_term_factored t u v hz,
    carlsonPartialDeriv_regCarlsonRSlit_pair_mixed t u v hz]
  ring
end DirichletTransform.TwoVariable
