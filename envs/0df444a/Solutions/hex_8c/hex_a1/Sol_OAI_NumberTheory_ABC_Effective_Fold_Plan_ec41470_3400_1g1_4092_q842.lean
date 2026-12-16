-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4092_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:56:03.826276+00:00
-- url     : https://prove2.me/submissions/21503b2e-4677-4c2f-8fa3-57afd9011e9e

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_54.hex_29.Def_OAIQ842AE017
import Theorems.hex_59.hex_70.Thm_OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1g1_4026_q842
import Theorems.hex_37.hex_4f.Thm_OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1g1_4035_q842
import Theorems.hex_b7.hex_c9.Thm_OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1g1_4072_q842
import Theorems.hex_fb.hex_c1.Thm_OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1g1_4074_q842
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_32.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natEq_q842
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
import Theorems.hex_71.hex_8a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist_q842
import Theorems.hex_d2.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join_q842
import Theorems.hex_30.hex_b3.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left_q842
import Theorems.hex_57.hex_3a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge_q842
import Theorems.hex_04.hex_04.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right_q842
import Theorems.hex_0d.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single_q842
import Theorems.hex_d3.hex_fa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL_q842
import Theorems.hex_5a.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR_q842
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_fd.hex_50.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
import Theorems.hex_b9.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_q842
import Theorems.hex_c9.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_q842
import Theorems.hex_7b.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_q842
import Theorems.hex_38.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM_q842
import Theorems.hex_e5.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_q842
import Theorems.hex_fc.hex_ff.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_q842
import Theorems.hex_7a.hex_15.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_q842
import Theorems.hex_b3.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_q842
import Theorems.hex_65.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_q842
import Theorems.hex_5c.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_q842
import Theorems.hex_a4.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_q842
import Theorems.hex_52.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_q842
import Theorems.hex_d2.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_q842
import Theorems.hex_af.hex_69.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_q842
import Theorems.hex_a4.hex_02.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_q842
import Theorems.hex_c4.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_q842
import Theorems.hex_b1.hex_5b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_q842
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_29.hex_83.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kinv_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_32.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_inv_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_85.hex_e0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_d7.hex_94.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_right_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_f1.hex_73.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLt_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_20.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_pow_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842
import Theorems.hex_7c.hex_ae.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_splitGuard_q842

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Scl_Generate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating the log-linear diagram for `scl`

Given real comparisons, introduce LP variables for real expressions occurring
in them and for auxiliary expressions including logarithms. Add guarded
linear constraints (rules) by applying theorems about supported operations.

* `Gen.M`: builder monad. Intern real expressions as variables. Some light
  head normalization by *definitional* equality. Otherwise syntactic,
  except that definitional equality is also tried on apparent matches up to
  implicit/proof arguments.
* `lemmaAt`: apply rule theorem(s) based on the syntax. We assume standard
  instances, numerals etc. Proof checking up to Lean as usual.
* `visit`: emit rules based on the syntax, which can introduce more terms.
  E.g., a product will generally introduce logs — important for cancellation
  across inequalities with common factors. `close`: breadth-first expansion.
* Numerical coefficients: recognize some syntax trees as syntactically
  evaluating to rational numbers and shortcut this expansion (for speed
  and simplicity). In particular, multiplying by the coefficient gives
  a linear equation, recorded without conditions or auxiliary quantities.
  Preserve the log aspect too, with approximation of logs of constants.
* `deepen`: heuristically add more logs, increasing coverage where log
  cuts could help.
* `Monomial`: short AC product keys with proofs.
* `Expand`:
  * lift "rewrites" such as x = y + z (a rule on linear terms, possibly
    guarded) to products: from a product involving x add the corresponding
    products involving y and z, and a rule by distributivity. Don't go
    for full expansion; do some of it when it seems affordable.
  * create explicit "gap" terms (`gapsFor`), especially for asymptotics
    with exponents known strictly ordered. E.g., with a < b, this can
    help show that b log x beats a log x by a lot.
-/


/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

section

namespace Proof

theorem rfl' (x : ℝ) : x = x := rfl

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_NetworkConstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

namespace Plan

noncomputable section

variable {p : Params} (r : Plan p) {P : PacketSys (G p.s ℤ)} (b : Pad p P r.pad)

private theorem ec41470_2000_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)

private theorem ec41470_2000_1_293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_121 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)

private theorem ec41470_2000_1_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)

private theorem ec41470_2000_1_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_121 (ec41470_2000_1_290 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)

private theorem ec41470_2000_1_296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_2000_1_292 p r)

private theorem ec41470_2000_1_298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_2000_1_292 p r)

private theorem ec41470_2000_1_301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_2000_1_292 p r)

private theorem ec41470_2000_1_302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_2000_1_292 p r)

private theorem ec41470_2000_1_304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_2000_1_292 p r)

private theorem ec41470_2000_1_306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_19) ec41470_2000_1_154 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_2000_1_19)) (Nat.mul n ec41470_2000_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_304 p r ec41470_2000_1_19 ec41470_2000_1_154

private theorem ec41470_2000_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_120 (ec41470_2000_1_289 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_120 (ec41470_2000_1_31 p r) (ec41470_2000_1_289 p) (ec41470_2000_1_295 p r)

private theorem ec41470_2000_1_312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_115 (ec41470_2000_1_287 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_115 (ec41470_2000_1_47 p) (ec41470_2000_1_287 p) (ec41470_2000_1_311 p r)

private theorem ec41470_2000_1_314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_112 (ec41470_2000_1_285 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_112 (ec41470_2000_1_89 p) (ec41470_2000_1_285 p) (ec41470_2000_1_312 p r)

private theorem ec41470_2000_1_315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_111 (ec41470_2000_1_283 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_111 (ec41470_2000_1_88 p) (ec41470_2000_1_283 p) (ec41470_2000_1_314 p r)

private theorem ec41470_2000_1_318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_108 (ec41470_2000_1_282 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_108 (ec41470_2000_1_90 p) (ec41470_2000_1_282 p) (ec41470_2000_1_315 p r)

private theorem ec41470_2000_1_322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_105 (ec41470_2000_1_281 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_105 (ec41470_2000_1_56 p) (ec41470_2000_1_281 p) (ec41470_2000_1_318 p r)

private theorem ec41470_2000_1_327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_103 (ec41470_2000_1_279 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_103 (ec41470_2000_1_99 p) (ec41470_2000_1_279 p) (ec41470_2000_1_322 p r)

private theorem ec41470_2000_1_334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_101 (ec41470_2000_1_275 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_101 (ec41470_2000_1_114 p) (ec41470_2000_1_275 p) (ec41470_2000_1_327 p r)

private theorem ec41470_2000_1_338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_100 (ec41470_2000_1_273 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_100 (ec41470_2000_1_41 p) (ec41470_2000_1_273 p) (ec41470_2000_1_334 p r)

private theorem ec41470_2000_1_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_97 (ec41470_2000_1_269 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_97 ec41470_2000_1_106 (ec41470_2000_1_269 p) (ec41470_2000_1_338 p r)

private theorem ec41470_2000_1_352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_95 (ec41470_2000_1_266 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_95 (ec41470_2000_1_18 p) (ec41470_2000_1_266 p) (ec41470_2000_1_344 p r)

private theorem ec41470_2000_1_356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_91 (ec41470_2000_1_263 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_91 (ec41470_2000_1_14 p) (ec41470_2000_1_263 p) (ec41470_2000_1_352 p r)

private theorem ec41470_2000_1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_82 (ec41470_2000_1_261 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_82 ec41470_2000_1_13 (ec41470_2000_1_261 p) (ec41470_2000_1_356 p r)

private theorem ec41470_2000_1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 ec41470_2000_1_82) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_294 p r ec41470_2000_1_82 ec41470_2000_1_13 (ec41470_2000_1_261 p) (ec41470_2000_1_356 p r)

private theorem ec41470_2000_1_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) ec41470_2000_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_121 ec41470_2000_1_82) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_293 p r ec41470_2000_1_82 ec41470_2000_1_13 (ec41470_2000_1_261 p) (ec41470_2000_1_356 p r)

private theorem ec41470_2000_1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_13)) (Nat.mul (nat_lit 10) ec41470_2000_1_161) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_304 p r ec41470_2000_1_13 ec41470_2000_1_161 (nat_lit 10) (ec41470_2000_1_364 p r)

private theorem ec41470_2000_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) (Nat.mul (nat_lit 256) ec41470_2000_1_160) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_298 p r ec41470_2000_1_13 ec41470_2000_1_160 (nat_lit 256) (ec41470_2000_1_365 p r)

private theorem ec41470_2000_1_371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_76 (ec41470_2000_1_258 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_76 (ec41470_2000_1_75 p) (ec41470_2000_1_258 p) (ec41470_2000_1_363 p r)

private theorem ec41470_2000_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) ec41470_2000_1_16 ec41470_2000_1_153 → @Eq Real ec41470_2000_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_165 ec41470_2000_1_153) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_302 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_13) ec41470_2000_1_16 ec41470_2000_1_165 ec41470_2000_1_153 (ec41470_2000_1_367 p r)

private theorem ec41470_2000_1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_73 (ec41470_2000_1_255 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_73 ec41470_2000_1_19 (ec41470_2000_1_255 p) (ec41470_2000_1_371 p r)

private theorem ec41470_2000_1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 ec41470_2000_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_294 p r ec41470_2000_1_73 ec41470_2000_1_19 (ec41470_2000_1_255 p) (ec41470_2000_1_371 p r)

private theorem ec41470_2000_1_377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_19)) (Nat.mul (nat_lit 10) ec41470_2000_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_306 p r (nat_lit 10) (ec41470_2000_1_375 p r)

private theorem ec41470_2000_1_379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_69 (ec41470_2000_1_250 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_69 ec41470_2000_1_16 (ec41470_2000_1_250 p) (ec41470_2000_1_374 p r)

private theorem ec41470_2000_1_380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) ec41470_2000_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_121 ec41470_2000_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_293 p r ec41470_2000_1_69 ec41470_2000_1_16 (ec41470_2000_1_250 p) (ec41470_2000_1_374 p r)

private theorem ec41470_2000_1_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 ec41470_2000_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_294 p r ec41470_2000_1_69 ec41470_2000_1_16 (ec41470_2000_1_250 p) (ec41470_2000_1_374 p r)

private theorem ec41470_2000_1_383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_16) ec41470_2000_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16)) (Nat.add ec41470_2000_1_156 ec41470_2000_1_152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_296 p r ec41470_2000_1_33 ec41470_2000_1_16 ec41470_2000_1_156 ec41470_2000_1_152 (ec41470_2000_1_377 p r)

private theorem ec41470_2000_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_67 (ec41470_2000_1_229 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_67 (ec41470_2000_1_78 p) (ec41470_2000_1_229 p) (ec41470_2000_1_379 p r)

private theorem ec41470_2000_1_394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_65 (ec41470_2000_1_208 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_65 (ec41470_2000_1_93 p) (ec41470_2000_1_208 p) (ec41470_2000_1_386 p r)

private theorem ec41470_2000_1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) ec41470_2000_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_121 ec41470_2000_1_59) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_293 p r ec41470_2000_1_59 ec41470_2000_1_12 (ec41470_2000_1_198 p) (ec41470_2000_1_394 p r)

private theorem ec41470_2000_1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_59 (ec41470_2000_1_198 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_59 ec41470_2000_1_12 (ec41470_2000_1_198 p) (ec41470_2000_1_394 p r)

private theorem ec41470_2000_1_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_52 (ec41470_2000_1_173 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_52 (ec41470_2000_1_80 p) (ec41470_2000_1_173 p) (ec41470_2000_1_401 p r)

private theorem ec41470_2000_1_409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 ec41470_2000_1_42) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_294 p r ec41470_2000_1_42 ec41470_2000_1_77 (ec41470_2000_1_127 p) (ec41470_2000_1_406 p r)

private theorem ec41470_2000_1_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_2000_1_77)) (Nat.mul (nat_lit 594) ec41470_2000_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_304 p r ec41470_2000_1_77 ec41470_2000_1_136 (nat_lit 594) (ec41470_2000_1_409 p r)

private theorem ec41470_2000_1_423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) ec41470_2000_1_163 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_2000_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_140 ec41470_2000_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_301 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_2000_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) ec41470_2000_1_140 ec41470_2000_1_163 (ec41470_2000_1_417 p r)

private theorem ec41470_2000_1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_2000_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_165 ec41470_2000_1_153) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_372 p r (ec41470_2000_1_380 p r)

private theorem ec41470_2000_1_459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_165 ec41470_2000_1_153) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_458 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec41470_2000_1_465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16)) (Nat.add ec41470_2000_1_156 ec41470_2000_1_152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_383 p r (ec41470_2000_1_381 p r)

private theorem ec41470_2000_1_467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) ec41470_2000_1_12 ec41470_2000_1_147 → @Eq Real ec41470_2000_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_212 ec41470_2000_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_302 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16) ec41470_2000_1_12 ec41470_2000_1_212 ec41470_2000_1_147 (ec41470_2000_1_465 p r)

private theorem ec41470_2000_1_471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_2000_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_140 ec41470_2000_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_423 p r (ec41470_2000_1_368 p r)

private theorem ec41470_2000_1_472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_140 ec41470_2000_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_471 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec41470_2000_1_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_2000_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_212 ec41470_2000_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_467 p r (ec41470_2000_1_400 p r)

private theorem ec41470_2000_1_504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_212 ec41470_2000_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_503 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec41470_2444_1_21 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_2444_1_15 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_2444_1_15 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2444_1_15 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_2444_1_15 p) → @LE.le Real Real.instLE (ec41470_2444_1_15 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_2444_1_15 p)

private theorem ec41470_2444_1_36 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_2444_1_15 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) ec41470_2444_1_11)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) ec41470_2444_1_11)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_2444_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2444_1_15 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_2444_1_15 p) → @LE.le Real Real.instLE (ec41470_2444_1_15 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) ec41470_2444_1_11) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_2444_1_21 p ec41470_2444_1_11 ((by decide +kernel))).2

private theorem ec41470_2444_1_59 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_2444_1_43 ec41470_2444_1_10) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_2444_1_10) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_2444_1_10) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_2444_1_43 ec41470_2444_1_10 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_2444_1_95 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2444_1_9 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93

private theorem ec41470_2444_1_96 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2444_1_9 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93

private theorem ec41470_2444_1_97 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 ec41470_2444_1_9 ec41470_2444_1_93 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93

private theorem ec41470_2444_1_132 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 ec41470_2444_1_0 ec41470_2444_1_31 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 ec41470_2444_1_0 ec41470_2444_1_70 ec41470_2444_1_31 ec41470_2444_1_97

private theorem ec41470_2444_1_145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)

private theorem ec41470_2444_1_146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2444_1_51 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)

private theorem ec41470_2444_1_147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2444_1_51 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)

private theorem ec41470_2444_1_149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_51 (ec41470_2444_1_144 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)

private theorem ec41470_2444_1_157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2444_1_148 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2444_1_148 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2444_1_148 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_2444_1_148 p r)

private theorem ec41470_2444_1_160 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_48 (ec41470_2444_1_142 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_48 (ec41470_2444_1_92 p) (ec41470_2444_1_142 p r) (ec41470_2444_1_149 p r)

private theorem ec41470_2444_1_161 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_2444_1_70 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 (Nat.add ec41470_2444_1_32 ec41470_2444_1_42) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_2444_1_70 (nat_lit 0) (ec41470_2444_1_16 ec41470_2444_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_2444_1_98) (ec41470_2444_1_96 ec41470_2444_1_0 ec41470_2444_1_70 ec41470_2444_1_31 ec41470_2444_1_97) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_2444_1_98 ec41470_2444_1_32 ec41470_2444_1_42 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_2444_1_98 ec41470_2444_1_26 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_2444_1_98 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_2444_1_18 (nat_lit 0) ec41470_2444_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_2444_1_98) (ec41470_2444_1_95 (nat_lit 1) ec41470_2444_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_2444_1_132) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_2444_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_2444_1_18) ec41470_2444_1_70 ec41470_2444_1_27 ec41470_2444_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_2444_1_98 ec41470_2444_1_18 ec41470_2444_1_23 (nat_lit 10000000000) (ec41470_2444_1_96 (nat_lit 1) ec41470_2444_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_2444_1_132)) (ec41470_2444_1_95 ec41470_2444_1_0 ec41470_2444_1_70 ec41470_2444_1_31 ec41470_2444_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_2444_1_70 ec41470_2444_1_18 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_2444_1_59)))

private theorem ec41470_2444_1_162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_2444_1_15 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_2444_1_70 (ec41470_2444_1_15 p) ec41470_2444_1_161 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_2444_1_163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_44 (ec41470_2444_1_140 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_44 (ec41470_2444_1_13 p r) (ec41470_2444_1_140 p) (ec41470_2444_1_160 p r)

private theorem ec41470_2444_1_164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_40 (ec41470_2444_1_137 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_40 (ec41470_2444_1_50 p) (ec41470_2444_1_137 p) (ec41470_2444_1_163 p r)

private theorem ec41470_2444_1_165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_38 (ec41470_2444_1_134 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_38 ec41470_2444_1_8 (ec41470_2444_1_134 p) (ec41470_2444_1_164 p r)

private theorem ec41470_2444_1_166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)) ec41470_2444_1_6 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2444_1_51 ec41470_2444_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_147 p r ec41470_2444_1_35 ec41470_2444_1_6 (ec41470_2444_1_133 p) (ec41470_2444_1_165 p r)

private theorem ec41470_2444_1_167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_35 (ec41470_2444_1_133 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_35 ec41470_2444_1_6 (ec41470_2444_1_133 p) (ec41470_2444_1_165 p r)

private theorem ec41470_2444_1_168 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_34 (ec41470_2444_1_129 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_34 ec41470_2444_1_5 (ec41470_2444_1_129 p) (ec41470_2444_1_167 p r)

private theorem ec41470_2444_1_169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_30 (ec41470_2444_1_128 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_30 ec41470_2444_1_7 (ec41470_2444_1_128 p) (ec41470_2444_1_168 p r)

private theorem ec41470_2444_1_170 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_28 (ec41470_2444_1_122 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_28 ec41470_2444_1_45 (ec41470_2444_1_122 p) (ec41470_2444_1_169 p r)

private theorem ec41470_2444_1_172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_20 (ec41470_2444_1_114 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_20 (ec41470_2444_1_24 p) (ec41470_2444_1_114 p) (ec41470_2444_1_170 p r)

private theorem ec41470_2444_1_178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2444_1_148 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_2444_1_49 p) ec41470_2444_1_6) (Nat.add ec41470_2444_1_62 ec41470_2444_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_2444_1_148 p r) (ec41470_2444_1_49 p) ec41470_2444_1_6 ec41470_2444_1_62 ec41470_2444_1_79 (ec41470_2444_1_147 p r ec41470_2444_1_12 (ec41470_2444_1_49 p) ec41470_2444_1_94 (ec41470_2444_1_172 p r)) (ec41470_2444_1_166 p r)

private theorem ec41470_2444_1_182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_2444_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_2444_1_49 p) ec41470_2444_1_6) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2444_1_148 p r) (Nat.add ec41470_2444_1_90 ec41470_2444_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_157 p r (ec41470_2444_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_2444_1_49 p) ec41470_2444_1_6) ec41470_2444_1_90 ec41470_2444_1_107 (ec41470_2444_1_146 p r ec41470_2444_1_48 (ec41470_2444_1_92 p) (ec41470_2444_1_142 p r) (ec41470_2444_1_149 p r)) (ec41470_2444_1_178 p r)

private theorem ec41470_2444_1_191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2444_1_148 p r) (Nat.add ec41470_2444_1_90 ec41470_2444_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_182 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_2444_1_89 p) (ec41470_2444_1_46 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_2444_1_41 (ec41470_2444_1_46 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 ((ec41470_2444_1_36 p).1 (ec41470_2444_1_162 p)))

private theorem ec41470_3400_1_0 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec41470_3400_1_9 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec41470_3400_1_54 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_9 p).2

private theorem ec41470_3400_1_66 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_54 p).2

private theorem ec41470_3400_1_107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_66 p).2.2

private theorem ec41470_3400_1_124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_107 p).2

private theorem ec41470_3400_1_198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_87 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LE.le Real Real.instLE (ec41470_3400_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3400_1_87 p)

private theorem ec41470_3400_1_203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_3400_1_113)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) ec41470_3400_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842 (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_3400_1_113

private theorem ec41470_3400_1_225 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 8) (nat_lit 3) (nat_lit 2) ((by decide +kernel))

private theorem ec41470_3400_1_352 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 6) (nat_lit 1) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_3400_1_359 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec41470_3400_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_510 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1_510 p))) (ec41470_3400_1_510 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1_510 p)

private theorem ec41470_3400_1_536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_510 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_519 p).1

private theorem ec41470_3400_1_628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (ec41470_3400_1_16 p)) (@Nat.cast Real Real.instNatCast (ec41470_3400_1_466 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq_q842 (ec41470_3400_1_16 p) (ec41470_3400_1_466 p) (ec41470_3400_1_124 p).2.1

private theorem ec41470_3400_1_638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3400_1_477 (ec41470_3400_1_156 p)) (ec41470_3400_1_156 p) Bool.false (nat_lit 8) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3400_1_477 (ec41470_3400_1_156 p) Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 8))

private theorem ec41470_3400_1_888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_87 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_518 p) (ec41470_3400_1_87 p) (ec41470_3400_1_536 p) (ec41470_3400_1_0 p)

private theorem ec41470_3400_1_975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) ec41470_3400_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_198 p ec41470_3400_1_113 ((by decide +kernel))).2.1 (ec41470_3400_1_888 p)

private theorem ec41470_3400_1_1619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_156 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_513 p) (ec41470_3400_1_156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_514 p) (ec41470_3400_1_513 p) (ec41470_3400_1_975 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_513 p) (ec41470_3400_1_514 p) (ec41470_3400_1_203 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_156 p) (ec41470_3400_1_513 p) (ec41470_3400_1_628 p))

private theorem ec41470_3400_1_1766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_657 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_156 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3400_1_657 p) (ec41470_3400_1_156 p) Bool.false (nat_lit 8) (nat_lit 1) (ec41470_3400_1_638 p) ((by decide +kernel))).1 (ec41470_3400_1_1619 p)

private theorem ec41470_3400_1g1_7 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec41470_3400_1g1_26 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec41470_3400_1g1_36 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 6)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv_q842 Bool.false (nat_lit 6)

private theorem ec41470_3400_1g1_51 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (@OAI.NumberTheory.ABC.Effective.Fold.Plan.bounds p r).2

private theorem ec41470_3400_1g1_52 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_7 p).2

private theorem ec41470_3400_1g1_53 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_7 p).1

private theorem ec41470_3400_1g1_55 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec41470_3400_1g1_59 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_52 p).2

private theorem ec41470_3400_1g1_62 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1g1_51 p r).1

private theorem ec41470_3400_1g1_64 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1g1_46 p r))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1g1_46 p r))) (ec41470_3400_1g1_46 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1g1_46 p r)

private theorem ec41470_3400_1g1_68 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1g1_51 p r).2

private theorem ec41470_3400_1g1_76 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_2 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_2 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_2 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_2 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p))) (@LE.le Real Real.instLE (ec41470_3400_1g1_2 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1g1_2 p)

private theorem ec41470_3400_1g1_79 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec41470_3400_1g1_93 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_59 p).2.2

private theorem ec41470_3400_1g1_110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_93 p).2

private theorem ec41470_3400_1g1_111 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1g1_68 p r).2.2.2

private theorem ec41470_3400_1g1_112 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_93 p).1

private theorem ec41470_3400_1g1_130 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) n)) (@LT.lt Real Real.instLT (ec41470_3400_1g1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) n)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_3400_1g1_81 p)

private theorem ec41470_3400_1g1_133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_110 p).1

private theorem ec41470_3400_1g1_143 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec41470_3400_1g1_124 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3400_1g1_124 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3400_1g1_124

private theorem ec41470_3400_1g1_144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1g1_84 p)

private theorem ec41470_3400_1g1_150 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3400_1g1_81 p)

private theorem ec41470_3400_1g1_167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_77 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_77 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_77 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_77 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_77 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_77 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_77 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_77 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_77 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3400_1g1_77 p)

private theorem ec41470_3400_1g1_179 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

private theorem ec41470_3400_1g1_189 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 8) (nat_lit 3) (nat_lit 2) ((by decide +kernel))

private theorem ec41470_3400_1g1_191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_3400_1g1_108)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) ec41470_3400_1g1_108) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842 (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_3400_1g1_108

private theorem ec41470_3400_1g1_200 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3400_1g1_165), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1g1_165 s ec41470_3400_1g1_165 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec41470_3400_1g1_165

private theorem ec41470_3400_1g1_206 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3400_1g1_165) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1g1_165 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3400_1g1_165 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_165 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec41470_3400_1g1_165

private theorem ec41470_3400_1g1_217 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3400_1g1_165) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1g1_165 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3400_1g1_165 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_165 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec41470_3400_1g1_165

private theorem ec41470_3400_1g1_225 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3400_1g1_165) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3400_1g1_165 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3400_1g1_165 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec41470_3400_1g1_165 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3400_1g1_165 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec41470_3400_1g1_165

private theorem ec41470_3400_1g1_240 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3400_1g1_165) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1g1_165 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1g1_165 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec41470_3400_1g1_165

private theorem ec41470_3400_1g1_243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_29 p r) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_29 p r))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LT.lt Real Real.instLT (ec41470_3400_1g1_29 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_29 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_29 p r) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_29 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1g1_29 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_29 p r))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_29 p r) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_29 p r))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_29 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_29 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_29 p r) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_29 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1g1_29 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_29 p r))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_29 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_29 p r) → @LE.le Real Real.instLE (ec41470_3400_1g1_29 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_29 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_29 p r)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_29 p r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_29 p r)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_29 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_29 p r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_29 p r)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_144 p (ec41470_3400_1g1_29 p r)

private theorem ec41470_3400_1g1_290 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_3400_1g1_292 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 6) (nat_lit 1) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_3400_1g1_296 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec41470_3400_1g1_297 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec41470_3400_1g1_298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_89)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_89)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_89) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_55 p ec41470_3400_1g1_89 ((by decide +kernel))).2

private theorem ec41470_3400_1g1_300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_83)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_83)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_83) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_55 p ec41470_3400_1g1_83 ((by decide +kernel))).2

private theorem ec41470_3400_1g1_330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_130 p ec41470_3400_1g1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 107))).1

private theorem ec41470_3400_1g1_356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_105)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_105)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_105) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_150 p ec41470_3400_1g1_105 ((by decide +kernel))).2

private theorem ec41470_3400_1g1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_86)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_86)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_86) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_150 p ec41470_3400_1g1_86 ((by decide +kernel))).2

private theorem ec41470_3400_1g1_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_82)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_82)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_82) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_150 p ec41470_3400_1g1_82 ((by decide +kernel))).2

private theorem ec41470_3400_1g1_361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_105)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_356 p).2.1

private theorem ec41470_3400_1g1_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_86)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_357 p).2.1

private theorem ec41470_3400_1g1_406 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec41470_3400_1g1_382 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3400_1g1_382 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3400_1g1_382

private theorem ec41470_3400_1g1_424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_353 p r) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_66 p r) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_353 p r) (ec41470_3400_1g1_66 p r))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_353 p r) → @LT.lt Real Real.instLT (ec41470_3400_1g1_66 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_353 p r) (ec41470_3400_1g1_66 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_353 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_66 p r) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_353 p r) (ec41470_3400_1g1_66 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_353 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1g1_66 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_353 p r) (ec41470_3400_1g1_66 p r))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_353 p r) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_66 p r) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_353 p r) (ec41470_3400_1g1_66 p r))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_353 p r) → @LE.le Real Real.instLE (ec41470_3400_1g1_66 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_353 p r) (ec41470_3400_1g1_66 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_353 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_66 p r) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_353 p r) (ec41470_3400_1g1_66 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_353 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1g1_66 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_353 p r) (ec41470_3400_1g1_66 p r))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_353 p r) → @LE.le Real Real.instLE (ec41470_3400_1g1_353 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_353 p r) (ec41470_3400_1g1_66 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_66 p r) → @LE.le Real Real.instLE (ec41470_3400_1g1_66 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_353 p r) (ec41470_3400_1g1_66 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_353 p r) (ec41470_3400_1g1_66 p r)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_353 p r) (ec41470_3400_1g1_66 p r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_353 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_66 p r)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_353 p r) (ec41470_3400_1g1_66 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_353 p r) (ec41470_3400_1g1_66 p r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_353 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_66 p r)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1g1_353 p r) (ec41470_3400_1g1_66 p r)

private theorem ec41470_3400_1g1_449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1g1_432 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1g1_432 p))) (ec41470_3400_1g1_432 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1g1_432 p)

private theorem ec41470_3400_1g1_452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_435 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_3400_1g1_435 p)

private theorem ec41470_3400_1g1_453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1g1_434 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1g1_434 p))) (ec41470_3400_1g1_434 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1g1_434 p)

private theorem ec41470_3400_1g1_456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1g1_432 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_449 p).1

private theorem ec41470_3400_1g1_457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1g1_434 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_453 p).1

private theorem ec41470_3400_1g1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_433 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_433 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_433 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_433 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p))) (@LE.le Real Real.instLE (ec41470_3400_1g1_433 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1g1_433 p)

private theorem ec41470_3400_1g1_487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_80 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_387 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_80 p) → @LT.lt Real Real.instLT (ec41470_3400_1g1_387 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_80 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_387 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_80 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1g1_387 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_80 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_387 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_80 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_387 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_80 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_387 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_80 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1g1_387 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_80 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_80 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_387 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_387 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_387 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_387 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)

private theorem ec41470_3400_1g1_511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec41470_3400_1g1_432 p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec41470_3400_1g1_432 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec41470_3400_1g1_432 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) y) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_79 (nat_lit 8) (ec41470_3400_1g1_432 p)

private theorem ec41470_3400_1g1_529 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_3400_1g1_398 ec41470_3400_1g1_90) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_3400_1g1_90) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_3400_1g1_90) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_3400_1g1_398 ec41470_3400_1g1_90 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_3400_1g1_532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (ec41470_3400_1g1_13 p)) (@Nat.cast Real Real.instNatCast (ec41470_3400_1g1_402 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq_q842 (ec41470_3400_1g1_13 p) (ec41470_3400_1g1_402 p) (ec41470_3400_1g1_110 p).2.1

private theorem ec41470_3400_1g1_548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3400_1g1_403 (ec41470_3400_1g1_140 p)) (ec41470_3400_1g1_140 p) Bool.false (nat_lit 8) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3400_1g1_403 (ec41470_3400_1g1_140 p) Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 8))

private theorem ec41470_3400_1g1_580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1g1_557 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_557 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_557 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_557 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_557 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1g1_557 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_557 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_557 p))) (@LE.le Real Real.instLE (ec41470_3400_1g1_557 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1g1_557 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1g1_557 p)

private theorem ec41470_3400_1g1_614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_434 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_434 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_3400_1g1_434 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_3400_1g1_77 p) ec41470_3400_1g1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

private theorem ec41470_3400_1g1_617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_612 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_612 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_3400_1g1_612 p)

private theorem ec41470_3400_1g1_626 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3400_1g1_142 ec41470_3400_1g1_550 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3400_1g1_142 ec41470_3400_1g1_550) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_142 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec41470_3400_1g1_142 ec41470_3400_1g1_550

private theorem ec41470_3400_1g1_631 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3400_1g1_142 ec41470_3400_1g1_550 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3400_1g1_142 ec41470_3400_1g1_550 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec41470_3400_1g1_142 ec41470_3400_1g1_550

private theorem ec41470_3400_1g1_632 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3400_1g1_142 ec41470_3400_1g1_550 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3400_1g1_142 ec41470_3400_1g1_550) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_142 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec41470_3400_1g1_142 ec41470_3400_1g1_550

private theorem ec41470_3400_1g1_633 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3400_1g1_142 ec41470_3400_1g1_550 ec41470_3400_1g1_142 ec41470_3400_1g1_550 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec41470_3400_1g1_142 ec41470_3400_1g1_550

private theorem ec41470_3400_1g1_635 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1g1_630 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1g1_630 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3400_1g1_630

private theorem ec41470_3400_1g1_645 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_630 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_630 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3400_1g1_630

private theorem ec41470_3400_1g1_649 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_630 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_630 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3400_1g1_630

private theorem ec41470_3400_1g1_660 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_3400_1g1_104 ec41470_3400_1g1_602 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec41470_3400_1g1_104 ec41470_3400_1g1_602) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_104 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec41470_3400_1g1_104 ec41470_3400_1g1_602

private theorem ec41470_3400_1g1_662 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_3400_1g1_104 ec41470_3400_1g1_602 ec41470_3400_1g1_104 ec41470_3400_1g1_602 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec41470_3400_1g1_104 ec41470_3400_1g1_602

private theorem ec41470_3400_1g1_663 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_3400_1g1_104 ec41470_3400_1g1_602 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec41470_3400_1g1_104 ec41470_3400_1g1_602) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_104 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec41470_3400_1g1_104 ec41470_3400_1g1_602

private theorem ec41470_3400_1g1_670 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_661 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_661 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3400_1g1_661

private theorem ec41470_3400_1g1_675 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_661 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_661 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3400_1g1_661

private theorem ec41470_3400_1g1_678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec41470_3400_1g1_385 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec41470_3400_1g1_122 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1g1_385 p) (ec41470_3400_1g1_122 p) Bool.false (nat_lit 1) (nat_lit 0) (ec41470_3400_1g1_143 (ec41470_3400_1g1_122 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

private theorem ec41470_3400_1g1_685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3400_1g1_382 (ec41470_3400_1g1_430 p)) (ec41470_3400_1g1_430 p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_406 (ec41470_3400_1g1_430 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))

private theorem ec41470_3400_1g1_698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_435 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_475 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_435 p) → @LT.lt Real Real.instLT (ec41470_3400_1g1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_435 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_475 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_435 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1g1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_435 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_475 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_435 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_435 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_475 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_435 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1g1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_435 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_435 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_475 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_435 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_475 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_435 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_475 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)

private theorem ec41470_3400_1g1_707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_381 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_539 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_381 p) → @LT.lt Real Real.instLT (ec41470_3400_1g1_539 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_381 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_539 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_381 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1g1_539 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_381 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_539 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_381 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_539 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_381 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_539 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_381 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1g1_539 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_381 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_381 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_539 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_539 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_381 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_539 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_381 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_539 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)

private theorem ec41470_3400_1g1_720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_440 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_3400_1g1_457 p) (ec41470_3400_1g1_53 p)

private theorem ec41470_3400_1g1_722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_440 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_3400_1g1_440 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_3400_1g1_53 p) (ec41470_3400_1g1_457 p)

private theorem ec41470_3400_1g1_724 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3400_1g1_232 ec41470_3400_1g1_664 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3400_1g1_232 ec41470_3400_1g1_664) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_232 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec41470_3400_1g1_232 ec41470_3400_1g1_664

private theorem ec41470_3400_1g1_729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_78 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p)

private theorem ec41470_3400_1g1_730 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3400_1g1_232 ec41470_3400_1g1_664 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3400_1g1_232 ec41470_3400_1g1_664 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec41470_3400_1g1_232 ec41470_3400_1g1_664

private theorem ec41470_3400_1g1_733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_78 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p)

private theorem ec41470_3400_1g1_734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p)

private theorem ec41470_3400_1g1_735 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3400_1g1_232 ec41470_3400_1g1_664 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3400_1g1_232 ec41470_3400_1g1_664) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_232 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec41470_3400_1g1_232 ec41470_3400_1g1_664

private theorem ec41470_3400_1g1_738 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3400_1g1_232 ec41470_3400_1g1_664 ec41470_3400_1g1_232 ec41470_3400_1g1_664 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec41470_3400_1g1_232 ec41470_3400_1g1_664

private theorem ec41470_3400_1g1_739 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1g1_728 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1g1_728 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1g1_728 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3400_1g1_728

private theorem ec41470_3400_1g1_741 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_728 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_728 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3400_1g1_728

private theorem ec41470_3400_1g1_744 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1g1_728 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1g1_728 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3400_1g1_728

private theorem ec41470_3400_1g1_745 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_728 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_728 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3400_1g1_728

private theorem ec41470_3400_1g1_746 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_728 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_728 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1g1_728 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3400_1g1_728

private theorem ec41470_3400_1g1_747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_446 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_77 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_3400_1g1_446 p) (ec41470_3400_1g1_77 p) (ec41470_3400_1g1_26 p) (ec41470_3400_1g1_456 p)

private theorem ec41470_3400_1g1_748 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3400_1g1_169 ec41470_3400_1g1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec41470_3400_1g1_169 ec41470_3400_1g1_689) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_169 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec41470_3400_1g1_169 ec41470_3400_1g1_689

private theorem ec41470_3400_1g1_749 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3400_1g1_154 ec41470_3400_1g1_688 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec41470_3400_1g1_154 ec41470_3400_1g1_688) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_154 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec41470_3400_1g1_154 ec41470_3400_1g1_688

private theorem ec41470_3400_1g1_752 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3400_1g1_154 ec41470_3400_1g1_688 ec41470_3400_1g1_154 ec41470_3400_1g1_688 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec41470_3400_1g1_154 ec41470_3400_1g1_688

private theorem ec41470_3400_1g1_755 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3400_1g1_169 ec41470_3400_1g1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3400_1g1_169 ec41470_3400_1g1_689 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec41470_3400_1g1_169 ec41470_3400_1g1_689

private theorem ec41470_3400_1g1_756 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3400_1g1_154 ec41470_3400_1g1_688 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec41470_3400_1g1_154 ec41470_3400_1g1_688) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_154 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec41470_3400_1g1_154 ec41470_3400_1g1_688

private theorem ec41470_3400_1g1_757 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3400_1g1_154 ec41470_3400_1g1_688 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3400_1g1_154 ec41470_3400_1g1_688 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec41470_3400_1g1_154 ec41470_3400_1g1_688

private theorem ec41470_3400_1g1_758 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3400_1g1_169 ec41470_3400_1g1_689 ec41470_3400_1g1_169 ec41470_3400_1g1_689 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec41470_3400_1g1_169 ec41470_3400_1g1_689

private theorem ec41470_3400_1g1_759 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3400_1g1_169 ec41470_3400_1g1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec41470_3400_1g1_169 ec41470_3400_1g1_689) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_169 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec41470_3400_1g1_169 ec41470_3400_1g1_689

private theorem ec41470_3400_1g1_763 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_751 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_751 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3400_1g1_751

private theorem ec41470_3400_1g1_765 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_760 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_760 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3400_1g1_760

private theorem ec41470_3400_1g1_766 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1g1_751 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1g1_751 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3400_1g1_751

private theorem ec41470_3400_1g1_767 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_751 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_751 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3400_1g1_751

private theorem ec41470_3400_1g1_768 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_760 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_760 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3400_1g1_760

private theorem ec41470_3400_1g1_770 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_100 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712

private theorem ec41470_3400_1g1_773 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_100 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712

private theorem ec41470_3400_1g1_775 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712 ec41470_3400_1g1_100 ec41470_3400_1g1_712 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712

private theorem ec41470_3400_1g1_783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3400_1g1_141 (ec41470_3400_1g1_718 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3400_1g1_141 (ec41470_3400_1g1_718 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec41470_3400_1g1_141 (ec41470_3400_1g1_718 p)

private theorem ec41470_3400_1g1_785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3400_1g1_141 (ec41470_3400_1g1_718 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec41470_3400_1g1_141 (ec41470_3400_1g1_718 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_141 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec41470_3400_1g1_141 (ec41470_3400_1g1_718 p)

private theorem ec41470_3400_1g1_786 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3400_1g1_141 (ec41470_3400_1g1_718 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec41470_3400_1g1_141 (ec41470_3400_1g1_718 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_141 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec41470_3400_1g1_141 (ec41470_3400_1g1_718 p)

private theorem ec41470_3400_1g1_790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3400_1g1_141 (ec41470_3400_1g1_718 p) ec41470_3400_1g1_141 (ec41470_3400_1g1_718 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec41470_3400_1g1_141 (ec41470_3400_1g1_718 p)

private theorem ec41470_3400_1g1_793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_789 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_789 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1g1_789 p)

private theorem ec41470_3400_1g1_796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_789 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_789 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1g1_789 p)

private theorem ec41470_3400_1g1_797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_789 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_789 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1g1_789 p)

private theorem ec41470_3400_1g1_811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_89) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_298 p).1 (ec41470_3400_1g1_720 p)

private theorem ec41470_3400_1g1_823 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_3400_1g1_594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec41470_3400_1g1_594 Bool.false (nat_lit 10000000000) (nat_lit 1) ec41470_3400_1g1_529

private theorem ec41470_3400_1g1_834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_77 p) ec41470_3400_1g1_108) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_167 p ec41470_3400_1g1_108 ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_446 p) (ec41470_3400_1g1_77 p) (ec41470_3400_1g1_456 p) (ec41470_3400_1g1_26 p))

private theorem ec41470_3400_1g1_837 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_807 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_807 p) → @LT.lt Real Real.instLT (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_807 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_807 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_807 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_807 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_807 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_807 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_807 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_807 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_807 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_807 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)

private theorem ec41470_3400_1g1_839 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_728 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_124) ec41470_3400_1g1_257 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_728 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3400_1g1_124)) (Nat.mul n ec41470_3400_1g1_257) :=
  ec41470_3400_1g1_745 ec41470_3400_1g1_124 ec41470_3400_1g1_257

private theorem ec41470_3400_1g1_843 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1g1_165 ec41470_3400_1g1_801 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3400_1g1_165 ec41470_3400_1g1_801) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_165 d) :=
  ec41470_3400_1g1_206 ec41470_3400_1g1_801

private theorem ec41470_3400_1g1_844 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1g1_165 ec41470_3400_1g1_801 ec41470_3400_1g1_165 ec41470_3400_1g1_801 :=
  ec41470_3400_1g1_200 ec41470_3400_1g1_801

private theorem ec41470_3400_1g1_846 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1g1_165 ec41470_3400_1g1_801 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3400_1g1_165 ec41470_3400_1g1_801) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_165 d) :=
  ec41470_3400_1g1_217 ec41470_3400_1g1_801

private theorem ec41470_3400_1g1_848 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1g1_165 ec41470_3400_1g1_801 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1g1_165 ec41470_3400_1g1_801 d t :=
  ec41470_3400_1g1_240 ec41470_3400_1g1_801

private theorem ec41470_3400_1g1_854 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_847 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_847 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3400_1g1_847

private theorem ec41470_3400_1g1_856 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_847 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1g1_847 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3400_1g1_847

private theorem ec41470_3400_1g1_862 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1g1_165 (ec41470_3400_1g1_816 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3400_1g1_165 (ec41470_3400_1g1_816 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_165 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_206 (ec41470_3400_1g1_816 p)

private theorem ec41470_3400_1g1_863 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1g1_165 (ec41470_3400_1g1_816 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1g1_165 (ec41470_3400_1g1_816 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_240 (ec41470_3400_1g1_816 p)

private theorem ec41470_3400_1g1_866 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1g1_165 (ec41470_3400_1g1_816 p) ec41470_3400_1g1_165 (ec41470_3400_1g1_816 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_200 (ec41470_3400_1g1_816 p)

private theorem ec41470_3400_1g1_867 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1g1_165 (ec41470_3400_1g1_816 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3400_1g1_165 (ec41470_3400_1g1_816 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_165 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_217 (ec41470_3400_1g1_816 p)

private theorem ec41470_3400_1g1_873 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_865 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_865 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1g1_865 p)

private theorem ec41470_3400_1g1_874 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_865 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_865 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1g1_865 p)

private theorem ec41470_3400_1g1_958 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_742 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_584 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_742 p) → @LT.lt Real Real.instLT (ec41470_3400_1g1_584 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_742 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_584 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_742 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1g1_584 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_742 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_584 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_742 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_584 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_742 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_584 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_742 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1g1_584 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_742 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_742 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_584 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_584 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_742 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_584 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_742 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_584 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)

private theorem ec41470_3400_1g1_978 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3400_1g1_208 (ec41470_3400_1g1_901 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3400_1g1_208 (ec41470_3400_1g1_901 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec41470_3400_1g1_208 (ec41470_3400_1g1_901 p)

private theorem ec41470_3400_1g1_979 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3400_1g1_208 (ec41470_3400_1g1_901 p) ec41470_3400_1g1_208 (ec41470_3400_1g1_901 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec41470_3400_1g1_208 (ec41470_3400_1g1_901 p)

private theorem ec41470_3400_1g1_980 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3400_1g1_208 (ec41470_3400_1g1_901 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_3400_1g1_208 (ec41470_3400_1g1_901 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_208 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec41470_3400_1g1_208 (ec41470_3400_1g1_901 p)

private theorem ec41470_3400_1g1_981 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3400_1g1_208 (ec41470_3400_1g1_901 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_3400_1g1_208 (ec41470_3400_1g1_901 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_208 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec41470_3400_1g1_208 (ec41470_3400_1g1_901 p)

private theorem ec41470_3400_1g1_982 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_29 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_397 p) (ec41470_3400_1g1_29 p r) (ec41470_3400_1g1_811 p) (ec41470_3400_1g1_111 p r).1

private theorem ec41470_3400_1g1_983 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_976 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_976 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_976 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1g1_976 p)

private theorem ec41470_3400_1g1_992 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_976 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_976 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1g1_976 p)

private theorem ec41470_3400_1g1_997 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_976 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_976 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1g1_976 p)

private theorem ec41470_3400_1g1_1002 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_976 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_976 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1g1_976 p)

private theorem ec41470_3400_1g1_1003 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_976 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_976 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_976 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1g1_976 p)

private theorem ec41470_3400_1g1_1076 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3400_1g1_142 ec41470_3400_1g1_550 ec41470_3400_1g1_95 ec41470_3400_1g1_411 :=
  ec41470_3400_1g1_631 ec41470_3400_1g1_95 ec41470_3400_1g1_65 ec41470_3400_1g1_411 ec41470_3400_1g1_633

private theorem ec41470_3400_1g1_1155 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_3400_1g1_104 ec41470_3400_1g1_602 ec41470_3400_1g1_47 ec41470_3400_1g1_272 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec41470_3400_1g1_104 ec41470_3400_1g1_602 ec41470_3400_1g1_47 ec41470_3400_1g1_420 ec41470_3400_1g1_272 ec41470_3400_1g1_662

private theorem ec41470_3400_1g1_1185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), @LT.lt Real Real.instLT (ec41470_3400_1g1_1175 p) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_1175 p) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_1175 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec41470_3400_1g1_1175 p)

private theorem ec41470_3400_1g1_1276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_987 p) ec41470_3400_1g1_429) (ec41470_3400_1g1_987 p) Bool.false (nat_lit 1) (nat_lit 6) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right_q842 (ec41470_3400_1g1_987 p) ec41470_3400_1g1_429 Bool.false (nat_lit 1) (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv_q842 ec41470_3400_1g1_383 Bool.false (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 6)))

private theorem ec41470_3400_1g1_1294 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3400_1g1_232 ec41470_3400_1g1_664 ec41470_3400_1g1_158 ec41470_3400_1g1_549 :=
  ec41470_3400_1g1_730 ec41470_3400_1g1_158 ec41470_3400_1g1_58 ec41470_3400_1g1_549 ec41470_3400_1g1_738

private theorem ec41470_3400_1g1_1318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) ec41470_3400_1g1_11 (ec41470_3400_1g1_282 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) ec41470_3400_1g1_11 (ec41470_3400_1g1_557 p) (ec41470_3400_1g1_282 p) (ec41470_3400_1g1_734 p)

private theorem ec41470_3400_1g1_1343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_84 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_291 (OAI.NumberTheory.ABC.Effective.Params.H p) ec41470_3400_1g1_82) (ec41470_3400_1g1_84 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) ec41470_3400_1g1_82 ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_399 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec41470_3400_1g1_55 p ec41470_3400_1g1_103 ((by decide +kernel))).2.1 (ec41470_3400_1g1_720 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec41470_3400_1g1_399 p) (ec41470_3400_1g1_52 p).1))) (ec41470_3400_1g1_59 p).1

private theorem ec41470_3400_1g1_1344 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3400_1g1_169 ec41470_3400_1g1_689 ec41470_3400_1g1_87 ec41470_3400_1g1_408 :=
  ec41470_3400_1g1_755 ec41470_3400_1g1_87 ec41470_3400_1g1_420 ec41470_3400_1g1_408 ec41470_3400_1g1_758

private theorem ec41470_3400_1g1_1345 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3400_1g1_154 ec41470_3400_1g1_688 ec41470_3400_1g1_97 ec41470_3400_1g1_407 :=
  ec41470_3400_1g1_757 ec41470_3400_1g1_97 ec41470_3400_1g1_420 ec41470_3400_1g1_407 ec41470_3400_1g1_752

private theorem ec41470_3400_1g1_1379 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3400_1g1_142 ec41470_3400_1g1_550 ec41470_3400_1g1_37 ec41470_3400_1g1_277 :=
  ec41470_3400_1g1_631 ec41470_3400_1g1_37 ec41470_3400_1g1_54 ec41470_3400_1g1_277 ec41470_3400_1g1_1076

private theorem ec41470_3400_1g1_1381 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712 ec41470_3400_1g1_0 ec41470_3400_1g1_279 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712 ec41470_3400_1g1_0 ec41470_3400_1g1_594 ec41470_3400_1g1_279 ec41470_3400_1g1_775

private theorem ec41470_3400_1g1_1415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3400_1g1_141 (ec41470_3400_1g1_718 p) ec41470_3400_1g1_92 (ec41470_3400_1g1_628 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_783 p ec41470_3400_1g1_92 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_628 p) (ec41470_3400_1g1_790 p)

private theorem ec41470_3400_1g1_1422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_669 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_397 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3400_1g1_669 p) (ec41470_3400_1g1_397 p) Bool.false (nat_lit 2) (nat_lit 1) (ec41470_3400_1g1_406 (ec41470_3400_1g1_397 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 (ec41470_3400_1g1_811 p)

private theorem ec41470_3400_1g1_1463 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1g1_165 ec41470_3400_1g1_801 ec41470_3400_1g1_109 ec41470_3400_1g1_719 :=
  ec41470_3400_1g1_848 ec41470_3400_1g1_109 ec41470_3400_1g1_58 ec41470_3400_1g1_719 ec41470_3400_1g1_844

private theorem ec41470_3400_1g1_1473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1g1_165 (ec41470_3400_1g1_816 p) ec41470_3400_1g1_109 (ec41470_3400_1g1_436 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_863 p ec41470_3400_1g1_109 ec41470_3400_1g1_611 (ec41470_3400_1g1_436 p) (ec41470_3400_1g1_866 p)

private theorem ec41470_3400_1g1_1511 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3400_1g1_154 ec41470_3400_1g1_688 ec41470_3400_1g1_38 ec41470_3400_1g1_259 :=
  ec41470_3400_1g1_757 ec41470_3400_1g1_38 ec41470_3400_1g1_61 ec41470_3400_1g1_259 ec41470_3400_1g1_1345

private theorem ec41470_3400_1g1_1512 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3400_1g1_169 ec41470_3400_1g1_689 ec41470_3400_1g1_20 ec41470_3400_1g1_250 :=
  ec41470_3400_1g1_755 ec41470_3400_1g1_20 ec41470_3400_1g1_65 ec41470_3400_1g1_250 ec41470_3400_1g1_1344

private theorem ec41470_3400_1g1_1513 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3400_1g1_232 ec41470_3400_1g1_664 ec41470_3400_1g1_106 ec41470_3400_1g1_412 :=
  ec41470_3400_1g1_730 ec41470_3400_1g1_106 ec41470_3400_1g1_61 ec41470_3400_1g1_412 ec41470_3400_1g1_1294

private theorem ec41470_3400_1g1_1523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p)

private theorem ec41470_3400_1g1_1524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_85 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p)

private theorem ec41470_3400_1g1_1525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_85 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p)

private theorem ec41470_3400_1g1_1569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_140 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_431 p) (ec41470_3400_1g1_140 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_431 p) (ec41470_3400_1g1_834 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1g1_431 p) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_191 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1g1_140 p) (ec41470_3400_1g1_431 p) (ec41470_3400_1g1_532 p))

private theorem ec41470_3400_1g1_1578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_29 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1g1_243 p r).1 (ec41470_3400_1g1_1343 p) (ec41470_3400_1g1_982 p r)

private theorem ec41470_3400_1g1_1603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3400_1g1_208 (ec41470_3400_1g1_901 p) ec41470_3400_1g1_156 (ec41470_3400_1g1_737 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_978 p ec41470_3400_1g1_156 ec41470_3400_1g1_420 (ec41470_3400_1g1_737 p) (ec41470_3400_1g1_979 p)

private theorem ec41470_3400_1g1_1620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3400_1g1_141 (ec41470_3400_1g1_718 p) ec41470_3400_1g1_33 ec41470_3400_1g1_276 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_783 p ec41470_3400_1g1_33 (ec41470_3400_1g1_464 p) ec41470_3400_1g1_276 (ec41470_3400_1g1_1415 p)

private theorem ec41470_3400_1g1_1631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_29 p r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_29 p r))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1g1_243 p r).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3400_1g1_1578 p r)

private theorem ec41470_3400_1g1_1689 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3400_1g1_232 ec41470_3400_1g1_664 ec41470_3400_1g1_10 ec41470_3400_1g1_269 :=
  ec41470_3400_1g1_730 ec41470_3400_1g1_10 ec41470_3400_1g1_54 ec41470_3400_1g1_269 ec41470_3400_1g1_1513

private theorem ec41470_3400_1g1_1711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1g1_165 (ec41470_3400_1g1_816 p) ec41470_3400_1g1_9 ec41470_3400_1g1_278 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_863 p ec41470_3400_1g1_9 (ec41470_3400_1g1_149 p) ec41470_3400_1g1_278 (ec41470_3400_1g1_1473 p)

private theorem ec41470_3400_1g1_1716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_353 p r) (ec41470_3400_1g1_66 p r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_353 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_66 p r))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1g1_424 p r).2.2.2.2.2.2.2.2.2.2.1 ((ec41470_3400_1g1_424 p r).1 (ec41470_3400_1g1_1578 p r) (ec41470_3400_1g1_64 p r).1)

private theorem ec41470_3400_1g1_1752 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1g1_165 ec41470_3400_1g1_801 ec41470_3400_1g1_9 ec41470_3400_1g1_278 :=
  ec41470_3400_1g1_848 ec41470_3400_1g1_9 ec41470_3400_1g1_611 ec41470_3400_1g1_278 ec41470_3400_1g1_1463

private theorem ec41470_3400_1g1_1753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_557 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_140 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3400_1g1_557 p) (ec41470_3400_1g1_140 p) Bool.false (nat_lit 8) (nat_lit 1) (ec41470_3400_1g1_548 p) ((by decide +kernel))).1 (ec41470_3400_1g1_1569 p)

private theorem ec41470_3400_1g1_1772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_451 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p)

private theorem ec41470_3400_1g1_1773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p)

private theorem ec41470_3400_1g1_1774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p)

private theorem ec41470_3400_1g1_1775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_451 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p)

private theorem ec41470_3400_1g1_1777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1771 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1771 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1g1_1771 p)

private theorem ec41470_3400_1g1_1779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1771 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1771 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1771 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3400_1g1_1771 p)

private theorem ec41470_3400_1g1_1780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1771 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1771 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1g1_1771 p)

private theorem ec41470_3400_1g1_1781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1g1_1771 p)

private theorem ec41470_3400_1g1_1782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1771 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1771 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1g1_1771 p)

private theorem ec41470_3400_1g1_1783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1771 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1771 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_3400_1g1_1771 p)

private theorem ec41470_3400_1g1_1784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1g1_1771 p)

private theorem ec41470_3400_1g1_1785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1771 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1771 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1g1_1771 p)

private theorem ec41470_3400_1g1_1786 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1771 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1771 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3400_1g1_1771 p)

private theorem ec41470_3400_1g1_1798 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3400_1g1_232 ec41470_3400_1g1_664) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_232 (nat_lit 1)) :=
  ec41470_3400_1g1_735 (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec41470_3400_1g1_1689

private theorem ec41470_3400_1g1_1809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_478 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r)

private theorem ec41470_3400_1g1_1811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r)

private theorem ec41470_3400_1g1_1812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_478 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r)

private theorem ec41470_3400_1g1_1813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r)

private theorem ec41470_3400_1g1_1814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1810 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1810 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1810 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3400_1g1_1810 p r)

private theorem ec41470_3400_1g1_1815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1g1_1810 p r)

private theorem ec41470_3400_1g1_1816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1810 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1810 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_3400_1g1_1810 p r)

private theorem ec41470_3400_1g1_1817 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1810 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1810 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1g1_1810 p r)

private theorem ec41470_3400_1g1_1818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1810 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1810 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1g1_1810 p r)

private theorem ec41470_3400_1g1_1820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1810 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1810 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1g1_1810 p r)

private theorem ec41470_3400_1g1_1822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1810 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1810 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3400_1g1_1810 p r)

private theorem ec41470_3400_1g1_1823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1810 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1810 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1g1_1810 p r)

private theorem ec41470_3400_1g1_1824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1g1_1810 p r)

private theorem ec41470_3400_1g1_1846 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1771 p) ec41470_3400_1g1_420 ec41470_3400_1g1_589 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1771 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3400_1g1_420) (Nat.mul n ec41470_3400_1g1_589) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1782 p ec41470_3400_1g1_420 ec41470_3400_1g1_589

private theorem ec41470_3400_1g1_1852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3400_1g1_208 (ec41470_3400_1g1_901 p) ec41470_3400_1g1_72 (ec41470_3400_1g1_629 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_978 p ec41470_3400_1g1_72 ec41470_3400_1g1_194 (ec41470_3400_1g1_629 p) (ec41470_3400_1g1_1603 p)

private theorem ec41470_3400_1g1_1864 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1810 p r) ec41470_3400_1g1_420 ec41470_3400_1g1_625 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1810 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3400_1g1_420) (Nat.mul n ec41470_3400_1g1_625) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1817 p r ec41470_3400_1g1_420 ec41470_3400_1g1_625

private theorem ec41470_3400_1g1_1921 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3400_1g1_208 (ec41470_3400_1g1_901 p) ec41470_3400_1g1_48 ec41470_3400_1g1_262 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_978 p ec41470_3400_1g1_48 (ec41470_3400_1g1_464 p) ec41470_3400_1g1_262 (ec41470_3400_1g1_1852 p)

private theorem ec41470_3400_1g1_1949 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_3400_1g1_208 (ec41470_3400_1g1_901 p)) ec41470_3400_1g1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_208 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_980 p (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec41470_3400_1g1_1921 p)

private theorem ec41470_3400_1g1_1962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p) ec41470_3400_1g1_39 (ec41470_3400_1g1_1201 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p) ec41470_3400_1g1_39 (ec41470_3400_1g1_1004 p) (ec41470_3400_1g1_1201 p) (ec41470_3400_1g1_1523 p)

private theorem ec41470_3400_1g1_2023 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p) ec41470_3400_1g1_421 (ec41470_3400_1g1_1679 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1773 p ec41470_3400_1g1_421 ec41470_3400_1g1_58 (ec41470_3400_1g1_1679 p) (ec41470_3400_1g1_1774 p)

private theorem ec41470_3400_1g1_2036 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r) ec41470_3400_1g1_438 (ec41470_3400_1g1_1742 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1811 p r ec41470_3400_1g1_438 ec41470_3400_1g1_58 (ec41470_3400_1g1_1742 p r) (ec41470_3400_1g1_1813 p r)

private theorem ec41470_3400_1g1_2081 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_723 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_612 p) (ec41470_3400_1g1_475 p) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_723 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec41470_3400_1g1_530 p (ec41470_3400_1g1_612 p)) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_882 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_612 p) (ec41470_3400_1g1_592 p) (ec41470_3400_1g1_701 p) (ec41470_3400_1g1_882 p) (ec41470_3400_1g1_452 p) (ec41470_3400_1g1_617 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec41470_3400_1g1_435 p) ec41470_3400_1g1_124 (ec41470_3400_1g1_701 p) (ec41470_3400_1g1_701 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec41470_3400_1g1_701 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec41470_3400_1g1_612 p) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_701 p) (ec41470_3400_1g1_592 p) (ec41470_3400_1g1_882 p) (ec41470_3400_1g1_617 p) (ec41470_3400_1g1_452 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_701 p) ec41470_3400_1g1_124 (ec41470_3400_1g1_701 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec41470_3400_1g1_701 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec41470_3400_1g1_723 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1g1_612 p) (ec41470_3400_1g1_475 p) Bool.false (nat_lit 1) (nat_lit 0) (ec41470_3400_1g1_143 (ec41470_3400_1g1_475 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842))

private theorem ec41470_3400_1g1_2089 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1g1_594 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712 (Nat.add ec41470_3400_1g1_294 ec41470_3400_1g1_400) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1g1_594 (nat_lit 0) (ec41470_3400_1g1_135 ec41470_3400_1g1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_3400_1g1_776) (ec41470_3400_1g1_773 ec41470_3400_1g1_0 ec41470_3400_1g1_594 ec41470_3400_1g1_279 ec41470_3400_1g1_775) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3400_1g1_776 ec41470_3400_1g1_294 ec41470_3400_1g1_400 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3400_1g1_776 ec41470_3400_1g1_229 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3400_1g1_776 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1g1_124 (nat_lit 0) ec41470_3400_1g1_170 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_3400_1g1_776) (ec41470_3400_1g1_770 (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_3400_1g1_1381) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3400_1g1_776 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_3400_1g1_124) ec41470_3400_1g1_594 ec41470_3400_1g1_215 ec41470_3400_1g1_196 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3400_1g1_776 ec41470_3400_1g1_124 ec41470_3400_1g1_145 (nat_lit 10000000000) (ec41470_3400_1g1_773 (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_3400_1g1_1381)) (ec41470_3400_1g1_770 ec41470_3400_1g1_0 ec41470_3400_1g1_594 ec41470_3400_1g1_279 ec41470_3400_1g1_775) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_3400_1g1_594 ec41470_3400_1g1_124 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_3400_1g1_529)))

private theorem ec41470_3400_1g1_2091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_3400_1g1_594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec41470_3400_1g1_594 (ec41470_3400_1g1_81 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec41470_3400_1g1_2089

private theorem ec41470_3400_1g1_2092 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_81 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1g1_594 (ec41470_3400_1g1_81 p) ec41470_3400_1g1_2089 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_3400_1g1_2096 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_356 p).1 (ec41470_3400_1g1_2092 p)

private theorem ec41470_3400_1g1_2097 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_86) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_357 p).1 (ec41470_3400_1g1_2092 p)

private theorem ec41470_3400_1g1_2098 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_807 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_723 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_723 p) (ec41470_3400_1g1_2081 p)

private theorem ec41470_3400_1g1_2101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p) ec41470_3400_1g1_401 (ec41470_3400_1g1_1533 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1773 p ec41470_3400_1g1_401 ec41470_3400_1g1_611 (ec41470_3400_1g1_1533 p) (ec41470_3400_1g1_2023 p)

private theorem ec41470_3400_1g1_2108 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_687 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_430 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3400_1g1_687 p) (ec41470_3400_1g1_430 p) Bool.false (nat_lit 2) (nat_lit 1) (ec41470_3400_1g1_685 p) ((by decide +kernel))).1 (ec41470_3400_1g1_2096 p)

private theorem ec41470_3400_1g1_2109 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_698 p).1 (ec41470_3400_1g1_834 p) ((ec41470_3400_1g1_458 p).2.1 ((ec41470_3400_1g1_358 p).1 (ec41470_3400_1g1_2092 p)))

private theorem ec41470_3400_1g1_2111 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_435 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_475 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_698 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3400_1g1_2109 p)

private theorem ec41470_3400_1g1_2112 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r) ec41470_3400_1g1_416 (ec41470_3400_1g1_1589 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1811 p r ec41470_3400_1g1_416 ec41470_3400_1g1_611 (ec41470_3400_1g1_1589 p r) (ec41470_3400_1g1_2036 p r)

private theorem ec41470_3400_1g1_2134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p) ec41470_3400_1g1_371 (ec41470_3400_1g1_1409 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1773 p ec41470_3400_1g1_371 (ec41470_3400_1g1_700 p) (ec41470_3400_1g1_1409 p) (ec41470_3400_1g1_2101 p)

private theorem ec41470_3400_1g1_2148 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r) ec41470_3400_1g1_392 (ec41470_3400_1g1_1440 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1811 p r ec41470_3400_1g1_392 (ec41470_3400_1g1_700 p) (ec41470_3400_1g1_1440 p r) (ec41470_3400_1g1_2112 p r)

private theorem ec41470_3400_1g1_2166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p) ec41470_3400_1g1_347 (ec41470_3400_1g1_1293 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1773 p ec41470_3400_1g1_347 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_1293 p) (ec41470_3400_1g1_2134 p)

private theorem ec41470_3400_1g1_2167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p)) (ec41470_3400_1g1_149 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_451 ec41470_3400_1g1_347) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1775 p ec41470_3400_1g1_347 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_1293 p) (ec41470_3400_1g1_2134 p)

private theorem ec41470_3400_1g1_2210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r) ec41470_3400_1g1_368 (ec41470_3400_1g1_1410 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1811 p r ec41470_3400_1g1_368 (ec41470_3400_1g1_71 p r) (ec41470_3400_1g1_1410 p) (ec41470_3400_1g1_2148 p r)

private theorem ec41470_3400_1g1_2218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 971172477846844641477622008570871290291200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 971172477846844641477622008570871290291200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)

private theorem ec41470_3400_1g1_2219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)

private theorem ec41470_3400_1g1_2220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 971172477846844641477622008570871290291200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 971172477846844641477622008570871290291200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)

private theorem ec41470_3400_1g1_2221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 971172477846844641477622008570871290291200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 971172477846844641477622008570871290291200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 971172477846844641477622008570871290291200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)

private theorem ec41470_3400_1g1_2223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3400_1g1_2222 p r)

private theorem ec41470_3400_1g1_2224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1g1_2222 p r)

private theorem ec41470_3400_1g1_2225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3400_1g1_2222 p r)

private theorem ec41470_3400_1g1_2226 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1g1_2222 p r)

private theorem ec41470_3400_1g1_2227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1g1_2222 p r)

private theorem ec41470_3400_1g1_2228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1g1_2222 p r)

private theorem ec41470_3400_1g1_2229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1g1_2222 p r)

private theorem ec41470_3400_1g1_2230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_3400_1g1_2222 p r)

private theorem ec41470_3400_1g1_2231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1g1_2222 p r)

private theorem ec41470_3400_1g1_2232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_3400_1g1_2222 p r)

private theorem ec41470_3400_1g1_2233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec41470_3400_1g1_2222 p r)

private theorem ec41470_3400_1g1_2235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_124 ec41470_3400_1g1_959 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3400_1g1_124) (Nat.mul n ec41470_3400_1g1_959) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2231 p r ec41470_3400_1g1_124 ec41470_3400_1g1_959

private theorem ec41470_3400_1g1_2236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p) ec41470_3400_1g1_317 (ec41470_3400_1g1_1205 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1773 p ec41470_3400_1g1_317 ec41470_3400_1g1_65 (ec41470_3400_1g1_1205 p) (ec41470_3400_1g1_2166 p)

private theorem ec41470_3400_1g1_2237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_61 ec41470_3400_1g1_1135 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3400_1g1_61) (Nat.mul n ec41470_3400_1g1_1135) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2231 p r ec41470_3400_1g1_61 ec41470_3400_1g1_1135

private theorem ec41470_3400_1g1_2239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1942344955693695750710223629815464132684800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1942344955693695750710223629815464132684800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)

private theorem ec41470_3400_1g1_2240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1942344955693695750710223629815464132684800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1942344955693695750710223629815464132684800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)

private theorem ec41470_3400_1g1_2241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)

private theorem ec41470_3400_1g1_2242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1942344955693695750710223629815464132684800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1942344955693695750710223629815464132684800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)

private theorem ec41470_3400_1g1_2243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_3400_1g1_2238 p r)

private theorem ec41470_3400_1g1_2244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1g1_2238 p r)

private theorem ec41470_3400_1g1_2245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1g1_2238 p r)

private theorem ec41470_3400_1g1_2246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec41470_3400_1g1_2238 p r)

private theorem ec41470_3400_1g1_2247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1g1_2238 p r)

private theorem ec41470_3400_1g1_2248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1g1_2238 p r)

private theorem ec41470_3400_1g1_2249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3400_1g1_2238 p r)

private theorem ec41470_3400_1g1_2250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1g1_2238 p r)

private theorem ec41470_3400_1g1_2251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_3400_1g1_2238 p r)

private theorem ec41470_3400_1g1_2252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3400_1g1_2238 p r)

private theorem ec41470_3400_1g1_2253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1g1_2238 p r)

private theorem ec41470_3400_1g1_2254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_124 ec41470_3400_1g1_963 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3400_1g1_124) (Nat.mul n ec41470_3400_1g1_963) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2248 p r ec41470_3400_1g1_124 ec41470_3400_1g1_963

private theorem ec41470_3400_1g1_2255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_61 ec41470_3400_1g1_1150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3400_1g1_61) (Nat.mul n ec41470_3400_1g1_1150) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2248 p r ec41470_3400_1g1_61 ec41470_3400_1g1_1150

private theorem ec41470_3400_1g1_2257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r) ec41470_3400_1g1_349 (ec41470_3400_1g1_1295 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1811 p r ec41470_3400_1g1_349 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_1295 p) (ec41470_3400_1g1_2210 p r)

private theorem ec41470_3400_1g1_2258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r)) (ec41470_3400_1g1_149 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_478 ec41470_3400_1g1_349) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1812 p r ec41470_3400_1g1_349 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_1295 p) (ec41470_3400_1g1_2210 p r)

private theorem ec41470_3400_1g1_2259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_837 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_723 p) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_2109 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_723 p) (ec41470_3400_1g1_2081 p))) (ec41470_3400_1g1_1343 p)

private theorem ec41470_3400_1g1_2260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_451 ec41470_3400_1g1_263) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1772 p ec41470_3400_1g1_263 ec41470_3400_1g1_420 (ec41470_3400_1g1_1019 p) (ec41470_3400_1g1_2236 p)

private theorem ec41470_3400_1g1_2261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p) ec41470_3400_1g1_263 (ec41470_3400_1g1_1019 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1773 p ec41470_3400_1g1_263 ec41470_3400_1g1_420 (ec41470_3400_1g1_1019 p) (ec41470_3400_1g1_2236 p)

private theorem ec41470_3400_1g1_2262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p)) ec41470_3400_1g1_420 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_451 ec41470_3400_1g1_263) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1775 p ec41470_3400_1g1_263 ec41470_3400_1g1_420 (ec41470_3400_1g1_1019 p) (ec41470_3400_1g1_2236 p)

private theorem ec41470_3400_1g1_2263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_807 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_837 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3400_1g1_2259 p)

private theorem ec41470_3400_1g1_2264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_487 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_870 p) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_2259 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_870 p) (ec41470_3400_1g1_112 p))) ((ec41470_3400_1g1_300 p).1 (ec41470_3400_1g1_720 p))

private theorem ec41470_3400_1g1_2265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_387 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_487 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3400_1g1_2264 p)

private theorem ec41470_3400_1g1_2269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_478 ec41470_3400_1g1_329) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1809 p r ec41470_3400_1g1_329 ec41470_3400_1g1_420 (ec41470_3400_1g1_1122 p) (ec41470_3400_1g1_2257 p r)

private theorem ec41470_3400_1g1_2270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r) ec41470_3400_1g1_329 (ec41470_3400_1g1_1122 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1811 p r ec41470_3400_1g1_329 ec41470_3400_1g1_420 (ec41470_3400_1g1_1122 p) (ec41470_3400_1g1_2257 p r)

private theorem ec41470_3400_1g1_2271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r)) ec41470_3400_1g1_420 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_478 ec41470_3400_1g1_329) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1812 p r ec41470_3400_1g1_329 ec41470_3400_1g1_420 (ec41470_3400_1g1_1122 p) (ec41470_3400_1g1_2257 p r)

private theorem ec41470_3400_1g1_2273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p) ec41470_3400_1g1_207 (ec41470_3400_1g1_792 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1773 p ec41470_3400_1g1_207 (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_792 p) (ec41470_3400_1g1_2261 p)

private theorem ec41470_3400_1g1_2274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p) ec41470_3400_1g1_147 (ec41470_3400_1g1_703 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1773 p ec41470_3400_1g1_147 ec41470_3400_1g1_61 (ec41470_3400_1g1_703 p) (ec41470_3400_1g1_2273 p)

private theorem ec41470_3400_1g1_2275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p)) ec41470_3400_1g1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_451 ec41470_3400_1g1_147) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1775 p ec41470_3400_1g1_147 ec41470_3400_1g1_61 (ec41470_3400_1g1_703 p) (ec41470_3400_1g1_2273 p)

private theorem ec41470_3400_1g1_2276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r) ec41470_3400_1g1_283 (ec41470_3400_1g1_879 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1811 p r ec41470_3400_1g1_283 (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_879 p) (ec41470_3400_1g1_2270 p r)

private theorem ec41470_3400_1g1_2279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p) ec41470_3400_1g1_102 ec41470_3400_1g1_410 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1773 p ec41470_3400_1g1_102 (ec41470_3400_1g1_464 p) ec41470_3400_1g1_410 (ec41470_3400_1g1_2274 p)

private theorem ec41470_3400_1g1_2280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r) ec41470_3400_1g1_218 (ec41470_3400_1g1_794 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1811 p r ec41470_3400_1g1_218 ec41470_3400_1g1_65 (ec41470_3400_1g1_794 p) (ec41470_3400_1g1_2276 p r)

private theorem ec41470_3400_1g1_2281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p) ec41470_3400_1g1_40 ec41470_3400_1g1_255 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1773 p ec41470_3400_1g1_40 ec41470_3400_1g1_54 ec41470_3400_1g1_255 (ec41470_3400_1g1_2279 p)

private theorem ec41470_3400_1g1_2283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r) ec41470_3400_1g1_151 (ec41470_3400_1g1_704 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1811 p r ec41470_3400_1g1_151 ec41470_3400_1g1_61 (ec41470_3400_1g1_704 p) (ec41470_3400_1g1_2280 p r)

private theorem ec41470_3400_1g1_2284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r)) ec41470_3400_1g1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_478 ec41470_3400_1g1_151) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1812 p r ec41470_3400_1g1_151 ec41470_3400_1g1_61 (ec41470_3400_1g1_704 p) (ec41470_3400_1g1_2280 p r)

private theorem ec41470_3400_1g1_2286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_707 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_122 p) (ec41470_3400_1g1_385 p) ((ec41470_3400_1g1_76 p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_81 p) (ec41470_3400_1g1_2 p) (ec41470_3400_1g1_2092 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1g1_2 p) (ec41470_3400_1g1_81 p) (ec41470_3400_1g1_133 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1g1_385 p) (ec41470_3400_1g1_122 p) (ec41470_3400_1g1_678 p))) (ec41470_3400_1g1_2264 p)

private theorem ec41470_3400_1g1_2288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r) ec41470_3400_1g1_94 ec41470_3400_1g1_414 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1811 p r ec41470_3400_1g1_94 (ec41470_3400_1g1_464 p) ec41470_3400_1g1_414 (ec41470_3400_1g1_2283 p r)

private theorem ec41470_3400_1g1_2289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r) ec41470_3400_1g1_14 ec41470_3400_1g1_253 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1811 p r ec41470_3400_1g1_14 ec41470_3400_1g1_54 ec41470_3400_1g1_253 (ec41470_3400_1g1_2288 p r)

private theorem ec41470_3400_1g1_2293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_958 p).1 (ec41470_3400_1g1_2286 p) ((ec41470_3400_1g1_580 p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) (Nat.add ec41470_3400_1g1_293 ec41470_3400_1g1_396) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_557 p) (nat_lit 0) (ec41470_3400_1g1_118 ec41470_3400_1g1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3400_1g1_727 p)) (ec41470_3400_1g1_733 p ec41470_3400_1g1_11 (ec41470_3400_1g1_557 p) (ec41470_3400_1g1_282 p) (ec41470_3400_1g1_734 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1g1_727 p) ec41470_3400_1g1_293 ec41470_3400_1g1_396 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1g1_727 p) ec41470_3400_1g1_219 Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1g1_727 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_140 p) (nat_lit 0) ec41470_3400_1g1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1g1_727 p)) (ec41470_3400_1g1_729 p (nat_lit 1) (ec41470_3400_1g1_140 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec41470_3400_1g1_1318 p)) (ec41470_3400_1g1_1569 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1g1_727 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec41470_3400_1g1_140 p)) (ec41470_3400_1g1_557 p) ec41470_3400_1g1_233 ec41470_3400_1g1_237 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1g1_727 p) (ec41470_3400_1g1_140 p) ec41470_3400_1g1_160 (nat_lit 8) (ec41470_3400_1g1_733 p (nat_lit 1) (ec41470_3400_1g1_140 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec41470_3400_1g1_1318 p))) (ec41470_3400_1g1_729 p ec41470_3400_1g1_11 (ec41470_3400_1g1_557 p) (ec41470_3400_1g1_282 p) (ec41470_3400_1g1_734 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1g1_557 p) (ec41470_3400_1g1_140 p) Bool.false (nat_lit 8) (nat_lit 0) (ec41470_3400_1g1_548 p))))))

private theorem ec41470_3400_1g1_2299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_918 (ec41470_3400_1g1_2208 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_918 (ec41470_3400_1g1_376 p r) (ec41470_3400_1g1_2208 p r) (ec41470_3400_1g1_2219 p r)

private theorem ec41470_3400_1g1_2306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_924 (ec41470_3400_1g1_2216 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_924 (ec41470_3400_1g1_376 p r) (ec41470_3400_1g1_2216 p r) (ec41470_3400_1g1_2241 p r)

private theorem ec41470_3400_1g1_2307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_376 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_924) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_924 (ec41470_3400_1g1_376 p r) (ec41470_3400_1g1_2216 p r) (ec41470_3400_1g1_2241 p r)

private theorem ec41470_3400_1g1_2308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_376 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_924) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_924 (ec41470_3400_1g1_376 p r) (ec41470_3400_1g1_2216 p r) (ec41470_3400_1g1_2241 p r)

private theorem ec41470_3400_1g1_2309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.mul (Nat.succ (nat_lit 275199)) ec41470_3400_1g1_812) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1784 p ec41470_3400_1g1_812 Bool.false (nat_lit 275199) (ec41470_3400_1g1_1780 p ec41470_3400_1g1_116 ec41470_3400_1g1_54 ec41470_3400_1g1_624 ec41470_3400_1g1_495 (ec41470_3400_1g1_1777 p ec41470_3400_1g1_65 ec41470_3400_1g1_606 (nat_lit 10) (ec41470_3400_1g1_1772 p ec41470_3400_1g1_317 ec41470_3400_1g1_65 (ec41470_3400_1g1_1205 p) (ec41470_3400_1g1_2166 p))) (ec41470_3400_1g1_1775 p ec41470_3400_1g1_40 ec41470_3400_1g1_54 ec41470_3400_1g1_255 (ec41470_3400_1g1_2279 p)) ec41470_3400_1g1_179)

private theorem ec41470_3400_1g1_2310 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1g1_728 (Nat.add ec41470_3400_1g1_579 ec41470_3400_1g1_905) (Bool.or Bool.true Bool.true) :=
  ec41470_3400_1g1_739 ec41470_3400_1g1_579 ec41470_3400_1g1_905 Bool.true Bool.true (ec41470_3400_1g1_744 ec41470_3400_1g1_540 Bool.true (nat_lit 12799) (ec41470_3400_1g1_746 ec41470_3400_1g1_174 ec41470_3400_1g1_115 ec41470_3400_1g1_308 ec41470_3400_1g1_378 (ec41470_3400_1g1_839 (nat_lit 69) ec41470_3400_1g1_1798) (ec41470_3400_1g1_741 ec41470_3400_1g1_61 ec41470_3400_1g1_348 (nat_lit 100) (ec41470_3400_1g1_724 ec41470_3400_1g1_106 ec41470_3400_1g1_61 ec41470_3400_1g1_412 ec41470_3400_1g1_1294)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec41470_3400_1g1_154 ec41470_3400_1g1_688 (Nat.add ec41470_3400_1g1_508 ec41470_3400_1g1_514) ec41470_3400_1g1_174 ec41470_3400_1g1_115 (Nat.mul (nat_lit 69) ec41470_3400_1g1_223) (Nat.mul (nat_lit 100) ec41470_3400_1g1_275) (ec41470_3400_1g1_765 ec41470_3400_1g1_124 ec41470_3400_1g1_223 (nat_lit 69) (ec41470_3400_1g1_749 (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec41470_3400_1g1_1511)) (ec41470_3400_1g1_768 ec41470_3400_1g1_61 ec41470_3400_1g1_275 (nat_lit 100) (ec41470_3400_1g1_756 ec41470_3400_1g1_38 ec41470_3400_1g1_61 ec41470_3400_1g1_259 ec41470_3400_1g1_1345)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3400_1g1_760 ec41470_3400_1g1_508 ec41470_3400_1g1_514 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3400_1g1_760 ec41470_3400_1g1_174 ec41470_3400_1g1_441 ec41470_3400_1g1_270 ec41470_3400_1g1_344 (ec41470_3400_1g1_768 ec41470_3400_1g1_124 ec41470_3400_1g1_212 (nat_lit 69) (ec41470_3400_1g1_756 (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec41470_3400_1g1_1511)) (ec41470_3400_1g1_765 ec41470_3400_1g1_420 ec41470_3400_1g1_328 (nat_lit 100) (ec41470_3400_1g1_749 ec41470_3400_1g1_97 ec41470_3400_1g1_420 ec41470_3400_1g1_407 ec41470_3400_1g1_752)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3400_1g1_760 ec41470_3400_1g1_476 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3400_1g1_760 ec41470_3400_1g1_420 ec41470_3400_1g1_61 ec41470_3400_1g1_320 ec41470_3400_1g1_248 (ec41470_3400_1g1_756 ec41470_3400_1g1_97 ec41470_3400_1g1_420 ec41470_3400_1g1_407 ec41470_3400_1g1_752) (ec41470_3400_1g1_749 ec41470_3400_1g1_38 ec41470_3400_1g1_61 ec41470_3400_1g1_259 ec41470_3400_1g1_1345) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec41470_3400_1g1_739 ec41470_3400_1g1_562 ec41470_3400_1g1_711 Bool.true Bool.false (ec41470_3400_1g1_744 ec41470_3400_1g1_520 Bool.true (nat_lit 99) (ec41470_3400_1g1_746 ec41470_3400_1g1_184 ec41470_3400_1g1_134 ec41470_3400_1g1_309 ec41470_3400_1g1_342 (ec41470_3400_1g1_839 (nat_lit 20493) ec41470_3400_1g1_1798) (ec41470_3400_1g1_741 ec41470_3400_1g1_54 ec41470_3400_1g1_312 (nat_lit 1280) (ec41470_3400_1g1_724 ec41470_3400_1g1_10 ec41470_3400_1g1_54 ec41470_3400_1g1_269 ec41470_3400_1g1_1513)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec41470_3400_1g1_142 ec41470_3400_1g1_550 (Nat.add ec41470_3400_1g1_537 ec41470_3400_1g1_533) ec41470_3400_1g1_184 ec41470_3400_1g1_134 (Nat.mul (nat_lit 20493) ec41470_3400_1g1_198) (Nat.mul (nat_lit 1280) ec41470_3400_1g1_287) (ec41470_3400_1g1_649 ec41470_3400_1g1_124 ec41470_3400_1g1_198 (nat_lit 20493) (ec41470_3400_1g1_632 (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec41470_3400_1g1_1379)) (ec41470_3400_1g1_645 ec41470_3400_1g1_54 ec41470_3400_1g1_287 (nat_lit 1280) (ec41470_3400_1g1_626 ec41470_3400_1g1_37 ec41470_3400_1g1_54 ec41470_3400_1g1_277 ec41470_3400_1g1_1076)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3400_1g1_630 ec41470_3400_1g1_537 ec41470_3400_1g1_533 Bool.true Bool.false (ec41470_3400_1g1_635 ec41470_3400_1g1_498 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3400_1g1_630 ec41470_3400_1g1_184 ec41470_3400_1g1_132 ec41470_3400_1g1_247 ec41470_3400_1g1_338 (ec41470_3400_1g1_645 ec41470_3400_1g1_124 ec41470_3400_1g1_203 (nat_lit 20493) (ec41470_3400_1g1_626 (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec41470_3400_1g1_1379)) (ec41470_3400_1g1_649 ec41470_3400_1g1_65 ec41470_3400_1g1_315 (nat_lit 12800) (ec41470_3400_1g1_632 ec41470_3400_1g1_95 ec41470_3400_1g1_65 ec41470_3400_1g1_411 ec41470_3400_1g1_633)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec41470_3400_1g1_169 ec41470_3400_1g1_689 (Nat.add ec41470_3400_1g1_536 ec41470_3400_1g1_560) ec41470_3400_1g1_184 ec41470_3400_1g1_132 (Nat.mul (nat_lit 20493) ec41470_3400_1g1_224) (Nat.mul (nat_lit 12800) ec41470_3400_1g1_268) (ec41470_3400_1g1_767 ec41470_3400_1g1_124 ec41470_3400_1g1_224 (nat_lit 20493) (ec41470_3400_1g1_759 (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec41470_3400_1g1_1512)) (ec41470_3400_1g1_763 ec41470_3400_1g1_65 ec41470_3400_1g1_268 (nat_lit 12800) (ec41470_3400_1g1_748 ec41470_3400_1g1_20 ec41470_3400_1g1_65 ec41470_3400_1g1_250 ec41470_3400_1g1_1344)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3400_1g1_751 ec41470_3400_1g1_536 ec41470_3400_1g1_560 Bool.true Bool.false (ec41470_3400_1g1_766 ec41470_3400_1g1_496 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3400_1g1_751 ec41470_3400_1g1_174 ec41470_3400_1g1_441 ec41470_3400_1g1_285 ec41470_3400_1g1_335 (ec41470_3400_1g1_763 ec41470_3400_1g1_124 ec41470_3400_1g1_221 (nat_lit 69) (ec41470_3400_1g1_748 (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec41470_3400_1g1_1512)) (ec41470_3400_1g1_767 ec41470_3400_1g1_420 ec41470_3400_1g1_303 (nat_lit 100) (ec41470_3400_1g1_759 ec41470_3400_1g1_87 ec41470_3400_1g1_420 ec41470_3400_1g1_408 ec41470_3400_1g1_758)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec41470_3400_1g1_766 ec41470_3400_1g1_518 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec41470_3400_1g1_751 ec41470_3400_1g1_444 ec41470_3400_1g1_128 ec41470_3400_1g1_350 ec41470_3400_1g1_302 (ec41470_3400_1g1_763 ec41470_3400_1g1_420 ec41470_3400_1g1_322 (nat_lit 594) (ec41470_3400_1g1_748 ec41470_3400_1g1_87 ec41470_3400_1g1_420 ec41470_3400_1g1_408 ec41470_3400_1g1_758)) (ec41470_3400_1g1_767 ec41470_3400_1g1_65 ec41470_3400_1g1_284 (nat_lit 256) (ec41470_3400_1g1_759 ec41470_3400_1g1_20 ec41470_3400_1g1_65 ec41470_3400_1g1_250 ec41470_3400_1g1_1344)) ec41470_3400_1g1_297)))))) (ec41470_3400_1g1_635 ec41470_3400_1g1_493 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3400_1g1_630 ec41470_3400_1g1_116 ec41470_3400_1g1_54 ec41470_3400_1g1_351 ec41470_3400_1g1_281 (ec41470_3400_1g1_645 ec41470_3400_1g1_65 ec41470_3400_1g1_306 (nat_lit 10) (ec41470_3400_1g1_626 ec41470_3400_1g1_95 ec41470_3400_1g1_65 ec41470_3400_1g1_411 ec41470_3400_1g1_633)) (ec41470_3400_1g1_632 ec41470_3400_1g1_37 ec41470_3400_1g1_54 ec41470_3400_1g1_277 ec41470_3400_1g1_1076) ec41470_3400_1g1_179)))))) (ec41470_3400_1g1_744 ec41470_3400_1g1_695 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3400_1g1_728 ec41470_3400_1g1_258 ec41470_3400_1g1_58 ec41470_3400_1g1_547 ec41470_3400_1g1_367 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec41470_3400_1g1_728 ec41470_3400_1g1_139 ec41470_3400_1g1_54 ec41470_3400_1g1_373 ec41470_3400_1g1_319 (ec41470_3400_1g1_745 ec41470_3400_1g1_61 ec41470_3400_1g1_354 (nat_lit 10) (ec41470_3400_1g1_735 ec41470_3400_1g1_106 ec41470_3400_1g1_61 ec41470_3400_1g1_412 ec41470_3400_1g1_1294)) (ec41470_3400_1g1_735 ec41470_3400_1g1_10 ec41470_3400_1g1_54 ec41470_3400_1g1_269 ec41470_3400_1g1_1513)) (ec41470_3400_1g1_724 ec41470_3400_1g1_158 ec41470_3400_1g1_58 ec41470_3400_1g1_549 ec41470_3400_1g1_738) ec41470_3400_1g1_290)))

private theorem ec41470_3400_1g1_2311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3400_1g1_61 ec41470_3400_1g1_420 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_615 ec41470_3400_1g1_566) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1818 p r ec41470_3400_1g1_420 ec41470_3400_1g1_61 ec41470_3400_1g1_615 ec41470_3400_1g1_566 (ec41470_3400_1g1_2269 p r) (ec41470_3400_1g1_2284 p r)

private theorem ec41470_3400_1g1_2312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_615 ec41470_3400_1g1_566) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2311 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_3400_1g1_2313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) ec41470_3400_1g1_1308 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_900 ec41470_3400_1g1_1308) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1815 p r ec41470_3400_1g1_900 ec41470_3400_1g1_1308 Bool.false Bool.false (ec41470_3400_1g1_1824 p r ec41470_3400_1g1_885 Bool.false (nat_lit 3199) (ec41470_3400_1g1_1816 p r (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_202 p) ec41470_3400_1g1_610 ec41470_3400_1g1_658 (ec41470_3400_1g1_1809 p r ec41470_3400_1g1_283 (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_879 p) (ec41470_3400_1g1_2270 p r)) (ec41470_3400_1g1_1817 p r (ec41470_3400_1g1_149 p) ec41470_3400_1g1_642 (nat_lit 214) (ec41470_3400_1g1_2258 p r)) (ec41470_3400_1g1_361 p)))

private theorem ec41470_3400_1g1_2314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_2217 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_2268 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_2217 ec41470_3400_1g1_2268) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2227 p r ec41470_3400_1g1_2217 ec41470_3400_1g1_2268

private theorem ec41470_3400_1g1_2315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_2217 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_2268 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_2217 ec41470_3400_1g1_2268) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2314 p r Bool.true

private theorem ec41470_3400_1g1_2316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_2217 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_2268 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_2217 ec41470_3400_1g1_2268) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2315 p r Bool.true

private theorem ec41470_3400_1g1_2317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_464 p) (ec41470_3400_1g1_231 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_659 ec41470_3400_1g1_544) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1818 p r (ec41470_3400_1g1_231 p) (ec41470_3400_1g1_464 p) ec41470_3400_1g1_659 ec41470_3400_1g1_544 (ec41470_3400_1g1_1823 p r (ec41470_3400_1g1_149 p) ec41470_3400_1g1_640 (nat_lit 300) (ec41470_3400_1g1_1809 p r ec41470_3400_1g1_349 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_1295 p) (ec41470_3400_1g1_2210 p r))) (ec41470_3400_1g1_1812 p r ec41470_3400_1g1_94 (ec41470_3400_1g1_464 p) ec41470_3400_1g1_414 (ec41470_3400_1g1_2283 p r))

private theorem ec41470_3400_1g1_2318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_659 ec41470_3400_1g1_544) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2317 p r (ec41470_3400_1g1_362 p)

private theorem ec41470_3400_1g1_2319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_3400_1g1_444 ec41470_3400_1g1_128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_634 ec41470_3400_1g1_600) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1822 p r ec41470_3400_1g1_444 ec41470_3400_1g1_128 ec41470_3400_1g1_634 ec41470_3400_1g1_600 (ec41470_3400_1g1_1823 p r ec41470_3400_1g1_420 ec41470_3400_1g1_615 (nat_lit 594) (ec41470_3400_1g1_2269 p r)) (ec41470_3400_1g1_1817 p r ec41470_3400_1g1_65 ec41470_3400_1g1_585 (nat_lit 256) (ec41470_3400_1g1_1812 p r ec41470_3400_1g1_218 ec41470_3400_1g1_65 (ec41470_3400_1g1_794 p) (ec41470_3400_1g1_2276 p r)))

private theorem ec41470_3400_1g1_2320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_634 ec41470_3400_1g1_600) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2319 p r ec41470_3400_1g1_297

private theorem ec41470_3400_1g1_2321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.mul (Nat.succ (nat_lit 2748799)) ec41470_3400_1g1_842) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1824 p r ec41470_3400_1g1_842 Bool.false (nat_lit 2748799) (ec41470_3400_1g1_2312 p r)

private theorem ec41470_3400_1g1_2322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1810 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_460 p) ec41470_3400_1g1_61) (Nat.add ec41470_3400_1g1_601 ec41470_3400_1g1_566) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1814 p r (ec41470_3400_1g1_460 p) ec41470_3400_1g1_61 ec41470_3400_1g1_601 ec41470_3400_1g1_566 (ec41470_3400_1g1_1812 p r ec41470_3400_1g1_283 (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_879 p) (ec41470_3400_1g1_2270 p r)) (ec41470_3400_1g1_2284 p r)

private theorem ec41470_3400_1g1_2323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3400_1g1_174 ec41470_3400_1g1_441 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add ec41470_3400_1g1_505 ec41470_3400_1g1_609) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1785 p ec41470_3400_1g1_174 ec41470_3400_1g1_441 ec41470_3400_1g1_505 ec41470_3400_1g1_609 (ec41470_3400_1g1_1777 p ec41470_3400_1g1_124 ec41470_3400_1g1_470 (nat_lit 69) (ec41470_3400_1g1_1772 p (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 90874012)) (ec41470_3400_1g1_2281 p))) (ec41470_3400_1g1_1846 p (nat_lit 100) (ec41470_3400_1g1_2262 p))

private theorem ec41470_3400_1g1_2324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add ec41470_3400_1g1_505 ec41470_3400_1g1_609) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2323 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_3400_1g1_2325 :
    @LT.lt Real Real.instLT ec41470_3400_1g1_185 ec41470_3400_1g1_131 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec41470_3400_1g1_232 ec41470_3400_1g1_664 (Nat.add ec41470_3400_1g1_579 ec41470_3400_1g1_905) ec41470_3400_1g1_185 ec41470_3400_1g1_131 (Nat.mul (nat_lit 5865) ec41470_3400_1g1_273) (Nat.mul (nat_lit 256) ec41470_3400_1g1_377) (ec41470_3400_1g1_741 ec41470_3400_1g1_124 ec41470_3400_1g1_273 (nat_lit 5865) (ec41470_3400_1g1_724 (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec41470_3400_1g1_1689)) (ec41470_3400_1g1_745 ec41470_3400_1g1_58 ec41470_3400_1g1_377 (nat_lit 256) (ec41470_3400_1g1_735 ec41470_3400_1g1_158 ec41470_3400_1g1_58 ec41470_3400_1g1_549 ec41470_3400_1g1_738)) (nat_lit 499) ((by decide +kernel)) ec41470_3400_1g1_2310

private theorem ec41470_3400_1g1_2326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1771 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1g1_139 ec41470_3400_1g1_54)) (Nat.add ec41470_3400_1g1_571 ec41470_3400_1g1_502) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_3400_1g1_1771 p) ec41470_3400_1g1_139 ec41470_3400_1g1_54 ec41470_3400_1g1_571 ec41470_3400_1g1_502 (ec41470_3400_1g1_1777 p ec41470_3400_1g1_61 ec41470_3400_1g1_556 (nat_lit 10) (ec41470_3400_1g1_1772 p ec41470_3400_1g1_147 ec41470_3400_1g1_61 (ec41470_3400_1g1_703 p) (ec41470_3400_1g1_2273 p))) (ec41470_3400_1g1_1772 p ec41470_3400_1g1_40 ec41470_3400_1g1_54 ec41470_3400_1g1_255 (ec41470_3400_1g1_2279 p))

private theorem ec41470_3400_1g1_2327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_3400_1g1_851) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1824 p r ec41470_3400_1g1_851 Bool.false (nat_lit 3199) (ec41470_3400_1g1_2318 p r)

private theorem ec41470_3400_1g1_2328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2256 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2272 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2256 ec41470_3400_1g1_2272) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_2256 ec41470_3400_1g1_2272

private theorem ec41470_3400_1g1_2329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2256 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2272 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2256 ec41470_3400_1g1_2272) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2328 p r Bool.true

private theorem ec41470_3400_1g1_2330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2256 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2272 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2256 ec41470_3400_1g1_2272) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2329 p r Bool.true

private theorem ec41470_3400_1g1_2331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.mul (Nat.succ (nat_lit 10749)) ec41470_3400_1g1_880) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1824 p r ec41470_3400_1g1_880 Bool.false (nat_lit 10749) (ec41470_3400_1g1_2320 p r)

private theorem ec41470_3400_1g1_2332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.mul (Nat.succ (nat_lit 91086)) ec41470_3400_1g1_802) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1784 p ec41470_3400_1g1_802 Bool.true (nat_lit 91086) (ec41470_3400_1g1_2324 p)

private theorem ec41470_3400_1g1_2333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1771 p) ec41470_3400_1g1_58 ec41470_3400_1g1_672 → @Eq Real ec41470_3400_1g1_58 ec41470_3400_1g1_258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add ec41470_3400_1g1_779 ec41470_3400_1g1_672) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1780 p ec41470_3400_1g1_258 ec41470_3400_1g1_58 ec41470_3400_1g1_779 ec41470_3400_1g1_672 (ec41470_3400_1g1_2326 p)

private theorem ec41470_3400_1g1_2334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) ec41470_3400_1g1_858 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_872 ec41470_3400_1g1_858) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1815 p r ec41470_3400_1g1_872 ec41470_3400_1g1_858 Bool.false Bool.false (ec41470_3400_1g1_2327 p r)

private theorem ec41470_3400_1g1_2335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) ec41470_3400_1g1_1472 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_892 ec41470_3400_1g1_1472) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1815 p r ec41470_3400_1g1_892 ec41470_3400_1g1_1472 Bool.false Bool.false (ec41470_3400_1g1_2331 p r)

private theorem ec41470_3400_1g1_2336 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1g1_847 (Nat.add ec41470_3400_1g1_260 ec41470_3400_1g1_352) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3400_1g1_847 ec41470_3400_1g1_185 ec41470_3400_1g1_131 ec41470_3400_1g1_260 ec41470_3400_1g1_352 (ec41470_3400_1g1_856 ec41470_3400_1g1_124 ec41470_3400_1g1_238 (nat_lit 5865) (ec41470_3400_1g1_846 (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec41470_3400_1g1_1752)) (ec41470_3400_1g1_854 ec41470_3400_1g1_58 ec41470_3400_1g1_307 (nat_lit 256) (ec41470_3400_1g1_843 ec41470_3400_1g1_109 ec41470_3400_1g1_58 ec41470_3400_1g1_719 ec41470_3400_1g1_844)) ec41470_3400_1g1_2325

private theorem ec41470_3400_1g1_2337 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1g1_847 ec41470_3400_1g1_512 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1g1_847 (Nat.add ec41470_3400_1g1_497 ec41470_3400_1g1_512) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3400_1g1_847 ec41470_3400_1g1_497 ec41470_3400_1g1_512 Bool.true Bool.false ec41470_3400_1g1_2336

private theorem ec41470_3400_1g1_2342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_700 p) (ec41470_3400_1g1_515 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add ec41470_3400_1g1_638 ec41470_3400_1g1_804) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1783 p (ec41470_3400_1g1_700 p) (ec41470_3400_1g1_515 p) ec41470_3400_1g1_638 ec41470_3400_1g1_804 (ec41470_3400_1g1_1772 p ec41470_3400_1g1_371 (ec41470_3400_1g1_700 p) (ec41470_3400_1g1_1409 p) (ec41470_3400_1g1_2101 p)) (ec41470_3400_1g1_1779 p (ec41470_3400_1g1_460 p) ec41470_3400_1g1_61 ec41470_3400_1g1_569 ec41470_3400_1g1_543 (ec41470_3400_1g1_1775 p ec41470_3400_1g1_207 (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_792 p) (ec41470_3400_1g1_2261 p)) (ec41470_3400_1g1_2275 p))

private theorem ec41470_3400_1g1_2343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1517 p) (Nat.add ec41470_3400_1g1_274 ec41470_3400_1g1_393) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1g1_1517 p) ec41470_3400_1g1_274 ec41470_3400_1g1_393 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1g1_1517 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_1004 p) (nat_lit 0) ec41470_3400_1g1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1g1_1517 p)) (ec41470_3400_1g1_1525 p ec41470_3400_1g1_39 (ec41470_3400_1g1_1004 p) (ec41470_3400_1g1_1201 p) (ec41470_3400_1g1_1523 p)) (ec41470_3400_1g1_2293 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1g1_1517 p) (ec41470_3400_1g1_1004 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec41470_3400_1g1_1175 p)) ec41470_3400_1g1_236 ec41470_3400_1g1_204 (ec41470_3400_1g1_1524 p ec41470_3400_1g1_39 (ec41470_3400_1g1_1004 p) (ec41470_3400_1g1_1201 p) (ec41470_3400_1g1_1523 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1g1_1517 p) (ec41470_3400_1g1_1175 p) ec41470_3400_1g1_146 (nat_lit 6) (ec41470_3400_1g1_1525 p (nat_lit 1) (ec41470_3400_1g1_1175 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec41470_3400_1g1_1962 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1g1_1175 p) (ec41470_3400_1g1_987 p) Bool.false (nat_lit 1) (nat_lit 5) (ec41470_3400_1g1_1276 p)))

private theorem ec41470_3400_1g1_2344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_3400_1g1_174 ec41470_3400_1g1_441 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_523 ec41470_3400_1g1_639) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1820 p r ec41470_3400_1g1_174 ec41470_3400_1g1_441 ec41470_3400_1g1_523 ec41470_3400_1g1_639 (ec41470_3400_1g1_1823 p r ec41470_3400_1g1_124 ec41470_3400_1g1_506 (nat_lit 69) (ec41470_3400_1g1_1809 p r (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 90886812)) (ec41470_3400_1g1_2289 p r))) (ec41470_3400_1g1_1864 p r (nat_lit 100) (ec41470_3400_1g1_2271 p r))

private theorem ec41470_3400_1g1_2345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_523 ec41470_3400_1g1_639) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2344 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_3400_1g1_2346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec41470_3400_1g1_58 ec41470_3400_1g1_258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add ec41470_3400_1g1_779 ec41470_3400_1g1_672) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2333 p (ec41470_3400_1g1_1775 p ec41470_3400_1g1_421 ec41470_3400_1g1_58 (ec41470_3400_1g1_1679 p) (ec41470_3400_1g1_1774 p))

private theorem ec41470_3400_1g1_2347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3400_1g1_54 ec41470_3400_1g1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_598 ec41470_3400_1g1_517) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1818 p r ec41470_3400_1g1_116 ec41470_3400_1g1_54 ec41470_3400_1g1_598 ec41470_3400_1g1_517 (ec41470_3400_1g1_1823 p r ec41470_3400_1g1_65 ec41470_3400_1g1_593 (nat_lit 10) (ec41470_3400_1g1_1809 p r ec41470_3400_1g1_218 ec41470_3400_1g1_65 (ec41470_3400_1g1_794 p) (ec41470_3400_1g1_2276 p r))) (ec41470_3400_1g1_1812 p r ec41470_3400_1g1_14 ec41470_3400_1g1_54 ec41470_3400_1g1_253 (ec41470_3400_1g1_2288 p r))

private theorem ec41470_3400_1g1_2348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add ec41470_3400_1g1_779 ec41470_3400_1g1_672) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2346 p ec41470_3400_1g1_290

private theorem ec41470_3400_1g1_2349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_598 ec41470_3400_1g1_517) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2347 p r ec41470_3400_1g1_179

private theorem ec41470_3400_1g1_2350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec41470_3400_1g1_464 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_700 p) ec41470_3400_1g1_448) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add ec41470_3400_1g1_522 ec41470_3400_1g1_875) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1786 p (ec41470_3400_1g1_464 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_700 p) ec41470_3400_1g1_448) ec41470_3400_1g1_522 ec41470_3400_1g1_875 (ec41470_3400_1g1_1772 p ec41470_3400_1g1_102 (ec41470_3400_1g1_464 p) ec41470_3400_1g1_410 (ec41470_3400_1g1_2274 p)) (ec41470_3400_1g1_1779 p (ec41470_3400_1g1_700 p) ec41470_3400_1g1_448 ec41470_3400_1g1_644 ec41470_3400_1g1_603 (ec41470_3400_1g1_1775 p ec41470_3400_1g1_371 (ec41470_3400_1g1_700 p) (ec41470_3400_1g1_1409 p) (ec41470_3400_1g1_2101 p)) (ec41470_3400_1g1_1846 p (nat_lit 8) (ec41470_3400_1g1_2262 p)))

private theorem ec41470_3400_1g1_2351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.mul (Nat.succ (nat_lit 91086)) ec41470_3400_1g1_828) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1824 p r ec41470_3400_1g1_828 Bool.true (nat_lit 91086) (ec41470_3400_1g1_2345 p r)

private theorem ec41470_3400_1g1_2352 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1g1_847 (Nat.add ec41470_3400_1g1_497 ec41470_3400_1g1_512) (Bool.or Bool.true Bool.false) :=
  ec41470_3400_1g1_2337 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3400_1g1_847 ec41470_3400_1g1_472 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3400_1g1_847 ec41470_3400_1g1_58 ec41470_3400_1g1_611 ec41470_3400_1g1_301 ec41470_3400_1g1_256 (ec41470_3400_1g1_846 ec41470_3400_1g1_109 ec41470_3400_1g1_58 ec41470_3400_1g1_719 ec41470_3400_1g1_844) (ec41470_3400_1g1_843 ec41470_3400_1g1_9 ec41470_3400_1g1_611 ec41470_3400_1g1_278 ec41470_3400_1g1_1463) ec41470_3400_1g1_823))

private theorem ec41470_3400_1g1_2353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1810 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1g1_139 ec41470_3400_1g1_54)) (Nat.add ec41470_3400_1g1_591 ec41470_3400_1g1_516) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_3400_1g1_1810 p r) ec41470_3400_1g1_139 ec41470_3400_1g1_54 ec41470_3400_1g1_591 ec41470_3400_1g1_516 (ec41470_3400_1g1_1823 p r ec41470_3400_1g1_61 ec41470_3400_1g1_574 (nat_lit 10) (ec41470_3400_1g1_1809 p r ec41470_3400_1g1_151 ec41470_3400_1g1_61 (ec41470_3400_1g1_704 p) (ec41470_3400_1g1_2280 p r))) (ec41470_3400_1g1_1809 p r ec41470_3400_1g1_14 ec41470_3400_1g1_54 ec41470_3400_1g1_253 (ec41470_3400_1g1_2288 p r))

private theorem ec41470_3400_1g1_2354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.mul (Nat.succ (nat_lit 275199)) ec41470_3400_1g1_814) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1824 p r ec41470_3400_1g1_814 Bool.false (nat_lit 275199) (ec41470_3400_1g1_2349 p r)

private theorem ec41470_3400_1g1_2355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.mul (Nat.succ (nat_lit 275199)) ec41470_3400_1g1_1062) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1784 p ec41470_3400_1g1_1062 Bool.false (nat_lit 275199) (ec41470_3400_1g1_2348 p)

private theorem ec41470_3400_1g1_2357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (ec41470_3400_1g1_127 p r) ec41470_3400_1g1_966 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_376 p r) (ec41470_3400_1g1_127 p r)) (Nat.add ec41470_3400_1g1_1414 ec41470_3400_1g1_966) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2223 p r (ec41470_3400_1g1_376 p r) (ec41470_3400_1g1_127 p r) ec41470_3400_1g1_1414 ec41470_3400_1g1_966 (ec41470_3400_1g1_2221 p r ec41470_3400_1g1_918 (ec41470_3400_1g1_376 p r) (ec41470_3400_1g1_2208 p r) (ec41470_3400_1g1_2219 p r))

private theorem ec41470_3400_1g1_2358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (ec41470_3400_1g1_321 p r) ec41470_3400_1g1_1601 → @Eq Real (ec41470_3400_1g1_376 p r) (ec41470_3400_1g1_321 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1411 ec41470_3400_1g1_1601) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2232 p r (ec41470_3400_1g1_376 p r) (ec41470_3400_1g1_321 p r) ec41470_3400_1g1_1411 ec41470_3400_1g1_1601 (ec41470_3400_1g1_2218 p r ec41470_3400_1g1_918 (ec41470_3400_1g1_376 p r) (ec41470_3400_1g1_2208 p r) (ec41470_3400_1g1_2219 p r))

private theorem ec41470_3400_1g1_2359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_1810 p r) ec41470_3400_1g1_58 ec41470_3400_1g1_692 → @Eq Real ec41470_3400_1g1_58 ec41470_3400_1g1_258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_800 ec41470_3400_1g1_692) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1818 p r ec41470_3400_1g1_258 ec41470_3400_1g1_58 ec41470_3400_1g1_800 ec41470_3400_1g1_692 (ec41470_3400_1g1_2353 p r)

private theorem ec41470_3400_1g1_2360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) ec41470_3400_1g1_824 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add ec41470_3400_1g1_1084 ec41470_3400_1g1_824) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1781 p ec41470_3400_1g1_1084 ec41470_3400_1g1_824 Bool.false Bool.false (ec41470_3400_1g1_2355 p)

private theorem ec41470_3400_1g1_2361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) ec41470_3400_1g1_947 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_826 ec41470_3400_1g1_947) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1815 p r ec41470_3400_1g1_826 ec41470_3400_1g1_947 Bool.false Bool.false (ec41470_3400_1g1_2354 p r)

private theorem ec41470_3400_1g1_2363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_127 p r) ec41470_3400_1g1_988 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_376 p r) (ec41470_3400_1g1_127 p r)) (Nat.add ec41470_3400_1g1_1421 ec41470_3400_1g1_988) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2252 p r (ec41470_3400_1g1_376 p r) (ec41470_3400_1g1_127 p r) ec41470_3400_1g1_1421 ec41470_3400_1g1_988 (ec41470_3400_1g1_2308 p r)

private theorem ec41470_3400_1g1_2364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_700 p) (ec41470_3400_1g1_515 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_674 ec41470_3400_1g1_831) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1816 p r (ec41470_3400_1g1_700 p) (ec41470_3400_1g1_515 p) ec41470_3400_1g1_674 ec41470_3400_1g1_831 (ec41470_3400_1g1_1809 p r ec41470_3400_1g1_392 (ec41470_3400_1g1_700 p) (ec41470_3400_1g1_1440 p r) (ec41470_3400_1g1_2112 p r)) (ec41470_3400_1g1_2322 p r)

private theorem ec41470_3400_1g1_2365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_321 p r) ec41470_3400_1g1_1632 → @Eq Real (ec41470_3400_1g1_376 p r) (ec41470_3400_1g1_321 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1420 ec41470_3400_1g1_1632) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2243 p r (ec41470_3400_1g1_376 p r) (ec41470_3400_1g1_321 p r) ec41470_3400_1g1_1420 ec41470_3400_1g1_1632 (ec41470_3400_1g1_2307 p r)

private theorem ec41470_3400_1g1_2366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add ec41470_3400_1g1_638 ec41470_3400_1g1_804) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2342 p (ec41470_3400_1g1_2108 p)

private theorem ec41470_3400_1g1_2367 :
    @LT.lt Real Real.instLT ec41470_3400_1g1_185 ec41470_3400_1g1_627 :=
  ec41470_3400_1g1_225 ec41470_3400_1g1_801 ec41470_3400_1g1_740 ec41470_3400_1g1_185 ec41470_3400_1g1_627 ec41470_3400_1g1_280 ec41470_3400_1g1_326 (ec41470_3400_1g1_854 ec41470_3400_1g1_124 ec41470_3400_1g1_216 (nat_lit 5865) (ec41470_3400_1g1_843 (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec41470_3400_1g1_1752)) (ec41470_3400_1g1_856 ec41470_3400_1g1_611 ec41470_3400_1g1_251 (nat_lit 256) (ec41470_3400_1g1_846 ec41470_3400_1g1_9 ec41470_3400_1g1_611 ec41470_3400_1g1_278 ec41470_3400_1g1_1463)) (nat_lit 0) ((by decide +kernel)) ec41470_3400_1g1_2352

private theorem ec41470_3400_1g1_2368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_1175 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p) (Nat.add ec41470_3400_1g1_274 ec41470_3400_1g1_393) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_1175 p) (nat_lit 0) (ec41470_3400_1g1_137 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3400_1g1_1517 p)) (ec41470_3400_1g1_1524 p (nat_lit 1) (ec41470_3400_1g1_1175 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec41470_3400_1g1_1962 p)) (nat_lit 5) ((by decide +kernel)) (ec41470_3400_1g1_2343 p)

private theorem ec41470_3400_1g1_2369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_3400_1g1_1064) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1784 p ec41470_3400_1g1_1064 Bool.false (nat_lit 3199) (ec41470_3400_1g1_2366 p)

private theorem ec41470_3400_1g1_2370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3400_1g1_58 ec41470_3400_1g1_258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_800 ec41470_3400_1g1_692) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2359 p r (ec41470_3400_1g1_1812 p r ec41470_3400_1g1_438 ec41470_3400_1g1_58 (ec41470_3400_1g1_1742 p r) (ec41470_3400_1g1_1813 p r))

private theorem ec41470_3400_1g1_2371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_800 ec41470_3400_1g1_692) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2370 p r ec41470_3400_1g1_290

private theorem ec41470_3400_1g1_2378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3400_1g1_464 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_71 p r) ec41470_3400_1g1_448) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_546 ec41470_3400_1g1_906) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1822 p r (ec41470_3400_1g1_464 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_71 p r) ec41470_3400_1g1_448) ec41470_3400_1g1_546 ec41470_3400_1g1_906 (ec41470_3400_1g1_1809 p r ec41470_3400_1g1_94 (ec41470_3400_1g1_464 p) ec41470_3400_1g1_414 (ec41470_3400_1g1_2283 p r)) (ec41470_3400_1g1_1814 p r (ec41470_3400_1g1_71 p r) ec41470_3400_1g1_448 ec41470_3400_1g1_657 ec41470_3400_1g1_643 (ec41470_3400_1g1_1812 p r ec41470_3400_1g1_368 (ec41470_3400_1g1_71 p r) (ec41470_3400_1g1_1410 p) (ec41470_3400_1g1_2148 p r)) (ec41470_3400_1g1_1864 p r (nat_lit 8) (ec41470_3400_1g1_2271 p r)))

private theorem ec41470_3400_1g1_2387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) ec41470_3400_1g1_1099 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add ec41470_3400_1g1_1083 ec41470_3400_1g1_1099) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1781 p ec41470_3400_1g1_1083 ec41470_3400_1g1_1099 Bool.false Bool.false (ec41470_3400_1g1_2369 p)

private theorem ec41470_3400_1g1_2388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_865 p) (Nat.add ec41470_3400_1g1_260 ec41470_3400_1g1_352) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1g1_865 p) ec41470_3400_1g1_185 ec41470_3400_1g1_627 ec41470_3400_1g1_260 ec41470_3400_1g1_352 (ec41470_3400_1g1_874 p ec41470_3400_1g1_124 ec41470_3400_1g1_238 (nat_lit 5865) (ec41470_3400_1g1_867 p (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec41470_3400_1g1_1711 p))) (ec41470_3400_1g1_873 p ec41470_3400_1g1_611 ec41470_3400_1g1_307 (nat_lit 256) (ec41470_3400_1g1_862 p ec41470_3400_1g1_109 ec41470_3400_1g1_611 (ec41470_3400_1g1_436 p) (ec41470_3400_1g1_866 p))) ec41470_3400_1g1_2367

private theorem ec41470_3400_1g1_2389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.mul (Nat.succ (nat_lit 275199)) ec41470_3400_1g1_1120) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1824 p r ec41470_3400_1g1_1120 Bool.false (nat_lit 275199) (ec41470_3400_1g1_2371 p r)

private theorem ec41470_3400_1g1_2390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_865 p) ec41470_3400_1g1_512 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_865 p) (Nat.add ec41470_3400_1g1_497 ec41470_3400_1g1_512) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1g1_865 p) ec41470_3400_1g1_497 ec41470_3400_1g1_512 Bool.true Bool.false (ec41470_3400_1g1_2388 p)

private theorem ec41470_3400_1g1_2393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_674 ec41470_3400_1g1_831) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2364 p r (ec41470_3400_1g1_2108 p)

private theorem ec41470_3400_1g1_2394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_513 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 ec41470_3400_1g1_907) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2218 p r ec41470_3400_1g1_907 (ec41470_3400_1g1_513 p r) (ec41470_3400_1g1_2171 p r) (ec41470_3400_1g1_2299 p r)

private theorem ec41470_3400_1g1_2395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (ec41470_3400_1g1_513 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_907) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_907 (ec41470_3400_1g1_513 p r) (ec41470_3400_1g1_2171 p r) (ec41470_3400_1g1_2299 p r)

private theorem ec41470_3400_1g1_2396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_907 (ec41470_3400_1g1_2171 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_907 (ec41470_3400_1g1_513 p r) (ec41470_3400_1g1_2171 p r) (ec41470_3400_1g1_2299 p r)

private theorem ec41470_3400_1g1_2397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_3400_1g1_1128) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1824 p r ec41470_3400_1g1_1128 Bool.false (nat_lit 3199) (ec41470_3400_1g1_2393 p r)

private theorem ec41470_3400_1g1_2399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (Nat.add ec41470_3400_1g1_2356 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) ec41470_3400_1g1_2356 s → @LE.le Real Real.instLE x y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_2356

private theorem ec41470_3400_1g1_2402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (ec41470_3400_1g1_432 p) kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (Nat.add ec41470_3400_1g1_2356 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) ec41470_3400_1g1_2356 s → @LE.le Real Real.instLE (ec41470_3400_1g1_432 p) y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2399 p r (ec41470_3400_1g1_432 p)

private theorem ec41470_3400_1g1_2403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (ec41470_3400_1g1_432 p) kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_46 p r))) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (Nat.add ec41470_3400_1g1_2356 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) ec41470_3400_1g1_2356 s → @LE.le Real Real.instLE (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_46 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2402 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_46 p r))

private theorem ec41470_3400_1g1_2404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (ec41470_3400_1g1_432 p) ec41470_3400_1g1_1260 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_46 p r))) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (Nat.add ec41470_3400_1g1_2356 (Nat.mul (Nat.succ n) (Nat.add ky ec41470_3400_1g1_1260)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) ec41470_3400_1g1_2356 s → @LE.le Real Real.instLE (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_46 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2403 p r ec41470_3400_1g1_1260

private theorem ec41470_3400_1g1_2405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (ec41470_3400_1g1_432 p) ec41470_3400_1g1_1260 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_46 p r))) (Nat.mul (nat_lit 256) ec41470_3400_1g1_1172) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (Nat.add ec41470_3400_1g1_2356 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec41470_3400_1g1_1172) ec41470_3400_1g1_1260)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) ec41470_3400_1g1_2356 s → @LE.le Real Real.instLE (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_46 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2404 p r (Nat.mul (nat_lit 256) ec41470_3400_1g1_1172)

private theorem ec41470_3400_1g1_2406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_917 (ec41470_3400_1g1_2209 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_917 (ec41470_3400_1g1_513 p r) (ec41470_3400_1g1_2209 p r) (ec41470_3400_1g1_2306 p r)

private theorem ec41470_3400_1g1_2407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_513 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_917) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_917 (ec41470_3400_1g1_513 p r) (ec41470_3400_1g1_2209 p r) (ec41470_3400_1g1_2306 p r)

private theorem ec41470_3400_1g1_2408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_513 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_917) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_917 (ec41470_3400_1g1_513 p r) (ec41470_3400_1g1_2209 p r) (ec41470_3400_1g1_2306 p r)

private theorem ec41470_3400_1g1_2409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) ec41470_3400_1g1_1144 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_1143 ec41470_3400_1g1_1144) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1815 p r ec41470_3400_1g1_1143 ec41470_3400_1g1_1144 Bool.false Bool.false (ec41470_3400_1g1_2397 p r)

private theorem ec41470_3400_1g1_2411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (Nat.add ec41470_3400_1g1_2362 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) ec41470_3400_1g1_2362 s → @LE.le Real Real.instLE x y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_2362

private theorem ec41470_3400_1g1_2414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_432 p) kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (Nat.add ec41470_3400_1g1_2362 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) ec41470_3400_1g1_2362 s → @LE.le Real Real.instLE (ec41470_3400_1g1_432 p) y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2411 p r (ec41470_3400_1g1_432 p)

private theorem ec41470_3400_1g1_2415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_432 p) kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_687 p))) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (Nat.add ec41470_3400_1g1_2362 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) ec41470_3400_1g1_2362 s → @LE.le Real Real.instLE (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_687 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2414 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_687 p))

private theorem ec41470_3400_1g1_2416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_432 p) ec41470_3400_1g1_1291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_687 p))) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (Nat.add ec41470_3400_1g1_2362 (Nat.mul (Nat.succ n) (Nat.add ky ec41470_3400_1g1_1291)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) ec41470_3400_1g1_2362 s → @LE.le Real Real.instLE (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_687 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2415 p r ec41470_3400_1g1_1291

private theorem ec41470_3400_1g1_2417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_432 p) ec41470_3400_1g1_1291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_687 p))) (Nat.mul (nat_lit 256) ec41470_3400_1g1_1208) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (Nat.add ec41470_3400_1g1_2362 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec41470_3400_1g1_1208) ec41470_3400_1g1_1291)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) ec41470_3400_1g1_2362 s → @LE.le Real Real.instLE (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_687 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2416 p r (Nat.mul (nat_lit 256) ec41470_3400_1g1_1208)

private theorem ec41470_3400_1g1_2418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_865 p) (Nat.add ec41470_3400_1g1_497 ec41470_3400_1g1_512) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2390 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1g1_865 p) ec41470_3400_1g1_472 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3400_1g1_865 p) ec41470_3400_1g1_611 (ec41470_3400_1g1_149 p) ec41470_3400_1g1_301 ec41470_3400_1g1_256 (ec41470_3400_1g1_867 p ec41470_3400_1g1_109 ec41470_3400_1g1_611 (ec41470_3400_1g1_436 p) (ec41470_3400_1g1_866 p)) (ec41470_3400_1g1_862 p ec41470_3400_1g1_9 (ec41470_3400_1g1_149 p) ec41470_3400_1g1_278 (ec41470_3400_1g1_1473 p)) (ec41470_3400_1g1_2091 p)))

private theorem ec41470_3400_1g1_2419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3400_1g1_185 (ec41470_3400_1g1_241 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_225 (ec41470_3400_1g1_816 p) ec41470_3400_1g1_740 ec41470_3400_1g1_185 (ec41470_3400_1g1_241 p) ec41470_3400_1g1_280 ec41470_3400_1g1_326 (ec41470_3400_1g1_873 p ec41470_3400_1g1_124 ec41470_3400_1g1_216 (nat_lit 5865) (ec41470_3400_1g1_862 p (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec41470_3400_1g1_1711 p))) (ec41470_3400_1g1_874 p (ec41470_3400_1g1_149 p) ec41470_3400_1g1_251 (nat_lit 256) (ec41470_3400_1g1_867 p ec41470_3400_1g1_9 (ec41470_3400_1g1_149 p) ec41470_3400_1g1_278 (ec41470_3400_1g1_1473 p))) (nat_lit 0) ((by decide +kernel)) (ec41470_3400_1g1_2418 p)

private theorem ec41470_3400_1g1_2420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add ec41470_3400_1g1_535 ec41470_3400_1g1_817) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1781 p ec41470_3400_1g1_535 ec41470_3400_1g1_817 Bool.true Bool.true (ec41470_3400_1g1_1784 p ec41470_3400_1g1_501 Bool.true (nat_lit 6285002) (ec41470_3400_1g1_1785 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1g1_124 (nat_lit 0) ec41470_3400_1g1_479 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1g1_1771 p)) (ec41470_3400_1g1_1775 p (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 90874012)) (ec41470_3400_1g1_2281 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec41470_3400_1g1_2332 p)

private theorem ec41470_3400_1g1_2421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add ec41470_3400_1g1_845 ec41470_3400_1g1_825) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1781 p ec41470_3400_1g1_845 ec41470_3400_1g1_825 Bool.false Bool.false (ec41470_3400_1g1_1784 p ec41470_3400_1g1_827 Bool.false (nat_lit 3199) (ec41470_3400_1g1_1780 p (ec41470_3400_1g1_231 p) (ec41470_3400_1g1_464 p) ec41470_3400_1g1_647 ec41470_3400_1g1_525 (ec41470_3400_1g1_1777 p (ec41470_3400_1g1_149 p) ec41470_3400_1g1_619 (nat_lit 300) (ec41470_3400_1g1_1772 p ec41470_3400_1g1_347 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_1293 p) (ec41470_3400_1g1_2134 p))) (ec41470_3400_1g1_1775 p ec41470_3400_1g1_102 (ec41470_3400_1g1_464 p) ec41470_3400_1g1_410 (ec41470_3400_1g1_2274 p)) (ec41470_3400_1g1_362 p))) (ec41470_3400_1g1_1784 p ec41470_3400_1g1_813 Bool.false (nat_lit 2748799) (ec41470_3400_1g1_1780 p ec41470_3400_1g1_420 ec41470_3400_1g1_61 ec41470_3400_1g1_590 ec41470_3400_1g1_543 (ec41470_3400_1g1_2260 p) (ec41470_3400_1g1_2275 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)))

private theorem ec41470_3400_1g1_2422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_789 p) (Nat.add ec41470_3400_1g1_266 ec41470_3400_1g1_346) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1g1_789 p) ec41470_3400_1g1_185 (ec41470_3400_1g1_241 p) ec41470_3400_1g1_266 ec41470_3400_1g1_346 (ec41470_3400_1g1_797 p ec41470_3400_1g1_124 ec41470_3400_1g1_209 (nat_lit 5865) (ec41470_3400_1g1_786 p (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec41470_3400_1g1_1620 p))) (ec41470_3400_1g1_793 p (ec41470_3400_1g1_149 p) ec41470_3400_1g1_305 (nat_lit 256) (ec41470_3400_1g1_785 p ec41470_3400_1g1_92 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_628 p) (ec41470_3400_1g1_790 p))) (ec41470_3400_1g1_2419 p)

private theorem ec41470_3400_1g1_2423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (ec41470_3400_1g1_465 p r) ec41470_3400_1g1_1597 → @Eq Real (ec41470_3400_1g1_513 p r) (ec41470_3400_1g1_465 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1405 ec41470_3400_1g1_1597) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2232 p r (ec41470_3400_1g1_513 p r) (ec41470_3400_1g1_465 p r) ec41470_3400_1g1_1405 ec41470_3400_1g1_1597 (ec41470_3400_1g1_2394 p r)

private theorem ec41470_3400_1g1_2424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_789 p) (Nat.mul (Nat.succ (nat_lit 299)) ec41470_3400_1g1_494) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_796 p ec41470_3400_1g1_494 Bool.true (nat_lit 299) (ec41470_3400_1g1_2422 p)

private theorem ec41470_3400_1g1_2425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_789 p) ec41470_3400_1g1_534 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_789 p) (Nat.add ec41470_3400_1g1_538 ec41470_3400_1g1_534) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1g1_789 p) ec41470_3400_1g1_538 ec41470_3400_1g1_534 Bool.true Bool.false (ec41470_3400_1g1_2424 p)

private theorem ec41470_3400_1g1_2426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_1026 ec41470_3400_1g1_1134) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1815 p r ec41470_3400_1g1_1026 ec41470_3400_1g1_1134 Bool.false Bool.false (ec41470_3400_1g1_1824 p r ec41470_3400_1g1_990 Bool.false (nat_lit 275199) (ec41470_3400_1g1_1818 p r ec41470_3400_1g1_58 ec41470_3400_1g1_611 ec41470_3400_1g1_691 ec41470_3400_1g1_682 (ec41470_3400_1g1_1809 p r ec41470_3400_1g1_438 ec41470_3400_1g1_58 (ec41470_3400_1g1_1742 p r) (ec41470_3400_1g1_1813 p r)) (ec41470_3400_1g1_1812 p r ec41470_3400_1g1_416 ec41470_3400_1g1_611 (ec41470_3400_1g1_1589 p r) (ec41470_3400_1g1_2036 p r)) ec41470_3400_1g1_823)) (ec41470_3400_1g1_2389 p r)

private theorem ec41470_3400_1g1_2427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_465 p r) ec41470_3400_1g1_1617 → @Eq Real (ec41470_3400_1g1_513 p r) (ec41470_3400_1g1_465 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1416 ec41470_3400_1g1_1617) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2243 p r (ec41470_3400_1g1_513 p r) (ec41470_3400_1g1_465 p r) ec41470_3400_1g1_1416 ec41470_3400_1g1_1617 (ec41470_3400_1g1_2407 p r)

private theorem ec41470_3400_1g1_2428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_789 p) (Nat.add ec41470_3400_1g1_538 ec41470_3400_1g1_534) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2425 p (ec41470_3400_1g1_796 p ec41470_3400_1g1_503 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1g1_789 p) (ec41470_3400_1g1_231 p) (ec41470_3400_1g1_464 p) ec41470_3400_1g1_339 ec41470_3400_1g1_261 (ec41470_3400_1g1_797 p (ec41470_3400_1g1_149 p) ec41470_3400_1g1_324 (nat_lit 300) (ec41470_3400_1g1_786 p ec41470_3400_1g1_92 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_628 p) (ec41470_3400_1g1_790 p))) (ec41470_3400_1g1_785 p ec41470_3400_1g1_33 (ec41470_3400_1g1_464 p) ec41470_3400_1g1_276 (ec41470_3400_1g1_1415 p)) (ec41470_3400_1g1_362 p)))

private theorem ec41470_3400_1g1_2435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_559 ec41470_3400_1g1_849) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1815 p r ec41470_3400_1g1_559 ec41470_3400_1g1_849 Bool.true Bool.true (ec41470_3400_1g1_1824 p r ec41470_3400_1g1_524 Bool.true (nat_lit 6285002) (ec41470_3400_1g1_1820 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1g1_124 (nat_lit 0) ec41470_3400_1g1_507 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1g1_1810 p r)) (ec41470_3400_1g1_1812 p r (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 90886812)) (ec41470_3400_1g1_2289 p r)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec41470_3400_1g1_2351 p r)

private theorem ec41470_3400_1g1_2436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3400_1g1_188 (ec41470_3400_1g1_483 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec41470_3400_1g1_141 (ec41470_3400_1g1_718 p) (Nat.add ec41470_3400_1g1_538 ec41470_3400_1g1_534) ec41470_3400_1g1_188 (ec41470_3400_1g1_483 p) (Nat.mul (nat_lit 439875) ec41470_3400_1g1_226) (Nat.mul (nat_lit 64) ec41470_3400_1g1_288) (ec41470_3400_1g1_793 p ec41470_3400_1g1_124 ec41470_3400_1g1_226 (nat_lit 439875) (ec41470_3400_1g1_785 p (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec41470_3400_1g1_1620 p))) (ec41470_3400_1g1_797 p (ec41470_3400_1g1_464 p) ec41470_3400_1g1_288 (nat_lit 64) (ec41470_3400_1g1_786 p ec41470_3400_1g1_33 (ec41470_3400_1g1_464 p) ec41470_3400_1g1_276 (ec41470_3400_1g1_1415 p))) (nat_lit 3) ((by decide +kernel)) (ec41470_3400_1g1_2428 p)

private theorem ec41470_3400_1g1_2437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_826 ec41470_3400_1g1_947) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2361 p r (ec41470_3400_1g1_1824 p r ec41470_3400_1g1_920 Bool.false (nat_lit 275199) (ec41470_3400_1g1_1822 p r ec41470_3400_1g1_611 (ec41470_3400_1g1_149 p) ec41470_3400_1g1_681 ec41470_3400_1g1_642 (ec41470_3400_1g1_1809 p r ec41470_3400_1g1_416 ec41470_3400_1g1_611 (ec41470_3400_1g1_1589 p r) (ec41470_3400_1g1_2036 p r)) (ec41470_3400_1g1_2258 p r) (ec41470_3400_1g1_2091 p)))

private theorem ec41470_3400_1g1_2438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_896 (ec41470_3400_1g1_2163 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_896 (ec41470_3400_1g1_427 p) (ec41470_3400_1g1_2163 p r) (ec41470_3400_1g1_2396 p r)

private theorem ec41470_3400_1g1_2440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (ec41470_3400_1g1_427 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_896) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_896 (ec41470_3400_1g1_427 p) (ec41470_3400_1g1_2163 p r) (ec41470_3400_1g1_2396 p r)

private theorem ec41470_3400_1g1_2441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_872 ec41470_3400_1g1_858) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2334 p r (ec41470_3400_1g1_2321 p r)

private theorem ec41470_3400_1g1_2442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) ec41470_3400_1g1_1521 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_1355 ec41470_3400_1g1_1521) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1815 p r ec41470_3400_1g1_1355 ec41470_3400_1g1_1521 Bool.false Bool.false (ec41470_3400_1g1_2437 p r)

private theorem ec41470_3400_1g1_2443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_902 (ec41470_3400_1g1_2174 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_902 (ec41470_3400_1g1_427 p) (ec41470_3400_1g1_2174 p r) (ec41470_3400_1g1_2406 p r)

private theorem ec41470_3400_1g1_2444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_427 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_902) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_902 (ec41470_3400_1g1_427 p) (ec41470_3400_1g1_2174 p r) (ec41470_3400_1g1_2406 p r)

private theorem ec41470_3400_1g1_2446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_976 p) (Nat.add ec41470_3400_1g1_327 ec41470_3400_1g1_345) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1003 p ec41470_3400_1g1_188 (ec41470_3400_1g1_483 p) ec41470_3400_1g1_327 ec41470_3400_1g1_345 (ec41470_3400_1g1_1002 p ec41470_3400_1g1_124 ec41470_3400_1g1_254 (nat_lit 439875) (ec41470_3400_1g1_981 p (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec41470_3400_1g1_1921 p))) (ec41470_3400_1g1_992 p (ec41470_3400_1g1_464 p) ec41470_3400_1g1_314 (nat_lit 64) (ec41470_3400_1g1_980 p ec41470_3400_1g1_48 (ec41470_3400_1g1_464 p) ec41470_3400_1g1_262 (ec41470_3400_1g1_1852 p))) (ec41470_3400_1g1_2436 p)

private theorem ec41470_3400_1g1_2447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_976 p) (Nat.mul (Nat.succ (nat_lit 9)) ec41470_3400_1g1_527) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_997 p ec41470_3400_1g1_527 Bool.true (nat_lit 9) (ec41470_3400_1g1_2446 p)

private theorem ec41470_3400_1g1_2448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_976 p) ec41470_3400_1g1_360 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_976 p) (Nat.add ec41470_3400_1g1_558 ec41470_3400_1g1_360) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_983 p ec41470_3400_1g1_558 ec41470_3400_1g1_360 Bool.true Bool.true (ec41470_3400_1g1_2447 p)

private theorem ec41470_3400_1g1_2449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add ec41470_3400_1g1_1084 ec41470_3400_1g1_824) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2360 p (ec41470_3400_1g1_2309 p)

private theorem ec41470_3400_1g1_2452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_976 p) (Nat.add ec41470_3400_1g1_558 ec41470_3400_1g1_360) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2448 p (ec41470_3400_1g1_997 p ec41470_3400_1g1_318 Bool.true (nat_lit 4370077) (ec41470_3400_1g1_1003 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1g1_124 (nat_lit 0) ec41470_3400_1g1_252 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1g1_976 p)) (ec41470_3400_1g1_1949 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec41470_3400_1g1_2453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_61 ec41470_3400_1g1_1135 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_427 p) ec41470_3400_1g1_61) (Nat.add ec41470_3400_1g1_1403 ec41470_3400_1g1_1135) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2223 p r (ec41470_3400_1g1_427 p) ec41470_3400_1g1_61 ec41470_3400_1g1_1403 ec41470_3400_1g1_1135 (ec41470_3400_1g1_2440 p r)

private theorem ec41470_3400_1g1_2461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_61 ec41470_3400_1g1_1150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_427 p) ec41470_3400_1g1_61) (Nat.add ec41470_3400_1g1_1413 ec41470_3400_1g1_1150) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2252 p r (ec41470_3400_1g1_427 p) ec41470_3400_1g1_61 ec41470_3400_1g1_1413 ec41470_3400_1g1_1150 (ec41470_3400_1g1_2444 p r)

private theorem ec41470_3400_1g1_2463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add ec41470_3400_1g1_944 ec41470_3400_1g1_1419) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1781 p ec41470_3400_1g1_944 ec41470_3400_1g1_1419 Bool.false Bool.false (ec41470_3400_1g1_1784 p ec41470_3400_1g1_923 Bool.false (nat_lit 275199) (ec41470_3400_1g1_1780 p ec41470_3400_1g1_58 ec41470_3400_1g1_611 ec41470_3400_1g1_666 ec41470_3400_1g1_654 (ec41470_3400_1g1_1772 p ec41470_3400_1g1_421 ec41470_3400_1g1_58 (ec41470_3400_1g1_1679 p) (ec41470_3400_1g1_1774 p)) (ec41470_3400_1g1_1775 p ec41470_3400_1g1_401 ec41470_3400_1g1_611 (ec41470_3400_1g1_1533 p) (ec41470_3400_1g1_2023 p)) ec41470_3400_1g1_823)) (ec41470_3400_1g1_2449 p)

private theorem ec41470_3400_1g1_2464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_1184 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 ec41470_3400_1g1_887) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2218 p r ec41470_3400_1g1_887 (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_2154 p r) (ec41470_3400_1g1_2438 p r)

private theorem ec41470_3400_1g1_2465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_887 (ec41470_3400_1g1_2154 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_887 (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_2154 p r) (ec41470_3400_1g1_2438 p r)

private theorem ec41470_3400_1g1_2467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_976 p) (Nat.add ec41470_3400_1g1_761 ec41470_3400_1g1_694) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_983 p ec41470_3400_1g1_761 ec41470_3400_1g1_694 Bool.true Bool.true (ec41470_3400_1g1_983 p ec41470_3400_1g1_409 ec41470_3400_1g1_595 Bool.false Bool.true (ec41470_3400_1g1_997 p ec41470_3400_1g1_380 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3400_1g1_976 p) ec41470_3400_1g1_194 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1g1_341 (nat_lit 0) (ec41470_3400_1g1_981 p ec41470_3400_1g1_72 ec41470_3400_1g1_194 (ec41470_3400_1g1_629 p) (ec41470_3400_1g1_1603 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3400_1g1_976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec41470_3400_1g1_194 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)))) (ec41470_3400_1g1_997 p ec41470_3400_1g1_577 Bool.true (nat_lit 4095) (ec41470_3400_1g1_1003 p ec41470_3400_1g1_442 ec41470_3400_1g1_183 ec41470_3400_1g1_394 ec41470_3400_1g1_310 (ec41470_3400_1g1_1002 p ec41470_3400_1g1_420 ec41470_3400_1g1_370 (nat_lit 10) (ec41470_3400_1g1_981 p ec41470_3400_1g1_156 ec41470_3400_1g1_420 (ec41470_3400_1g1_737 p) (ec41470_3400_1g1_979 p))) (ec41470_3400_1g1_992 p ec41470_3400_1g1_124 ec41470_3400_1g1_252 (nat_lit 7) (ec41470_3400_1g1_1949 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec41470_3400_1g1_104 ec41470_3400_1g1_602 (Nat.add ec41470_3400_1g1_271 ec41470_3400_1g1_205) ec41470_3400_1g1_442 ec41470_3400_1g1_183 (Nat.mul (nat_lit 10) ec41470_3400_1g1_235) (Nat.mul (nat_lit 7) ec41470_3400_1g1_155) (ec41470_3400_1g1_670 ec41470_3400_1g1_420 ec41470_3400_1g1_235 (nat_lit 10) (ec41470_3400_1g1_663 ec41470_3400_1g1_47 ec41470_3400_1g1_420 ec41470_3400_1g1_272 ec41470_3400_1g1_662)) (ec41470_3400_1g1_675 ec41470_3400_1g1_124 ec41470_3400_1g1_155 (nat_lit 7) (ec41470_3400_1g1_660 (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec41470_3400_1g1_1155)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3400_1g1_661 ec41470_3400_1g1_441 ec41470_3400_1g1_187 ec41470_3400_1g1_271 ec41470_3400_1g1_205 (ec41470_3400_1g1_675 ec41470_3400_1g1_420 ec41470_3400_1g1_239 (nat_lit 100) (ec41470_3400_1g1_660 ec41470_3400_1g1_47 ec41470_3400_1g1_420 ec41470_3400_1g1_272 ec41470_3400_1g1_662)) (ec41470_3400_1g1_670 ec41470_3400_1g1_124 ec41470_3400_1g1_157 (nat_lit 70) (ec41470_3400_1g1_663 (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec41470_3400_1g1_1155)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))))) (ec41470_3400_1g1_2452 p)

private theorem ec41470_3400_1g1_2468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add ec41470_3400_1g1_871 ec41470_3400_1g1_1263) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1781 p ec41470_3400_1g1_871 ec41470_3400_1g1_1263 Bool.false Bool.false (ec41470_3400_1g1_1784 p ec41470_3400_1g1_857 Bool.false (nat_lit 3199) (ec41470_3400_1g1_1783 p (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_202 p) ec41470_3400_1g1_564 ec41470_3400_1g1_641 (ec41470_3400_1g1_1772 p ec41470_3400_1g1_207 (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_792 p) (ec41470_3400_1g1_2261 p)) (ec41470_3400_1g1_1782 p (ec41470_3400_1g1_149 p) ec41470_3400_1g1_620 (nat_lit 214) (ec41470_3400_1g1_2167 p)) (ec41470_3400_1g1_361 p))) (ec41470_3400_1g1_2421 p)

private theorem ec41470_3400_1g1_2469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add ec41470_3400_1g1_884 ec41470_3400_1g1_1014) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1781 p ec41470_3400_1g1_884 ec41470_3400_1g1_1014 Bool.false Bool.true (ec41470_3400_1g1_1784 p ec41470_3400_1g1_869 Bool.false (nat_lit 10749) (ec41470_3400_1g1_1786 p ec41470_3400_1g1_444 ec41470_3400_1g1_128 ec41470_3400_1g1_597 ec41470_3400_1g1_618 (ec41470_3400_1g1_1777 p ec41470_3400_1g1_420 ec41470_3400_1g1_590 (nat_lit 594) (ec41470_3400_1g1_2260 p)) (ec41470_3400_1g1_1782 p ec41470_3400_1g1_65 ec41470_3400_1g1_605 (nat_lit 256) (ec41470_3400_1g1_1775 p ec41470_3400_1g1_317 ec41470_3400_1g1_65 (ec41470_3400_1g1_1205 p) (ec41470_3400_1g1_2166 p))) ec41470_3400_1g1_297)) (ec41470_3400_1g1_2420 p)

private theorem ec41470_3400_1g1_2470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) ec41470_3400_1g1_1693 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add ec41470_3400_1g1_1600 ec41470_3400_1g1_1693) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1781 p ec41470_3400_1g1_1600 ec41470_3400_1g1_1693 Bool.false Bool.false (ec41470_3400_1g1_2463 p)

private theorem ec41470_3400_1g1_2471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) ec41470_3400_1g1_1482 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add ec41470_3400_1g1_1418 ec41470_3400_1g1_1482) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1781 p ec41470_3400_1g1_1418 ec41470_3400_1g1_1482 Bool.true Bool.false (ec41470_3400_1g1_2469 p)

private theorem ec41470_3400_1g1_2472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_897 (ec41470_3400_1g1_2161 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_897 (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_2161 p r) (ec41470_3400_1g1_2443 p r)

private theorem ec41470_3400_1g1_2474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_1184 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_897) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_897 (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_2161 p r) (ec41470_3400_1g1_2443 p r)

private theorem ec41470_3400_1g1_2475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3400_1g1_561 (ec41470_3400_1g1_464 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec41470_3400_1g1_208 (ec41470_3400_1g1_901 p) (Nat.add ec41470_3400_1g1_761 ec41470_3400_1g1_694) ec41470_3400_1g1_561 (ec41470_3400_1g1_464 p) (Nat.add ec41470_3400_1g1_334 ec41470_3400_1g1_391) (ec41470_3400_1g1_244 ec41470_3400_1g1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3400_1g1_976 p) ec41470_3400_1g1_194 ec41470_3400_1g1_439 ec41470_3400_1g1_334 ec41470_3400_1g1_391 (ec41470_3400_1g1_980 p ec41470_3400_1g1_72 ec41470_3400_1g1_194 (ec41470_3400_1g1_629 p) (ec41470_3400_1g1_1603 p)) (ec41470_3400_1g1_992 p ec41470_3400_1g1_420 ec41470_3400_1g1_375 (nat_lit 64) (ec41470_3400_1g1_980 p ec41470_3400_1g1_156 ec41470_3400_1g1_420 (ec41470_3400_1g1_737 p) (ec41470_3400_1g1_979 p)))) (ec41470_3400_1g1_981 p ec41470_3400_1g1_48 (ec41470_3400_1g1_464 p) ec41470_3400_1g1_262 (ec41470_3400_1g1_1852 p)) (nat_lit 639) ((by decide +kernel)) (ec41470_3400_1g1_2467 p)

private theorem ec41470_3400_1g1_2476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_945 ec41470_3400_1g1_1070) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1815 p r ec41470_3400_1g1_945 ec41470_3400_1g1_1070 Bool.false Bool.true (ec41470_3400_1g1_1824 p r ec41470_3400_1g1_925 Bool.false (nat_lit 3199) (ec41470_3400_1g1_1822 p r (ec41470_3400_1g1_71 p r) (ec41470_3400_1g1_700 p) ec41470_3400_1g1_655 ec41470_3400_1g1_667 (ec41470_3400_1g1_1809 p r ec41470_3400_1g1_368 (ec41470_3400_1g1_71 p r) (ec41470_3400_1g1_1410 p) (ec41470_3400_1g1_2148 p r)) (ec41470_3400_1g1_1812 p r ec41470_3400_1g1_392 (ec41470_3400_1g1_700 p) (ec41470_3400_1g1_1440 p r) (ec41470_3400_1g1_2112 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_3400_1g1_46 p r) (ec41470_3400_1g1_687 p) (ec41470_3400_1g1_68 p r).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_430 p) (ec41470_3400_1g1_46 p r) (ec41470_3400_1g1_2096 p) (ec41470_3400_1g1_62 p r))))) (ec41470_3400_1g1_2435 p r)

private theorem ec41470_3400_1g1_2477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) ec41470_3400_1g1_1516 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_1439 ec41470_3400_1g1_1516) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1815 p r ec41470_3400_1g1_1439 ec41470_3400_1g1_1516 Bool.true Bool.false (ec41470_3400_1g1_2476 p r)

private theorem ec41470_3400_1g1_2478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_892 ec41470_3400_1g1_1472) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2335 p r (ec41470_3400_1g1_2426 p r)

private theorem ec41470_3400_1g1_2479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (ec41470_3400_1g1_513 p r) ec41470_3400_1g1_1406 → @LT.lt Real Real.instLT (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_513 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1392 ec41470_3400_1g1_1406) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2226 p r (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_513 p r) ec41470_3400_1g1_1392 ec41470_3400_1g1_1406 (ec41470_3400_1g1_2464 p r)

private theorem ec41470_3400_1g1_2480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_3400_1g1_432 p) ec41470_3400_1g1_175 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_3400_1g1_432 p) ec41470_3400_1g1_175) (ec41470_3400_1g1_464 p) ec41470_3400_1g1_561 (ec41470_3400_1g1_79 (nat_lit 64) (ec41470_3400_1g1_432 p) ec41470_3400_1g1_124 (ec41470_3400_1g1_2097 p)) (ec41470_3400_1g1_2475 p)

private theorem ec41470_3400_1g1_2487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3400_1g1_175 (ec41470_3400_1g1_432 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec41470_3400_1g1_432 p) ec41470_3400_1g1_175 (ec41470_3400_1g1_2480 p)

private theorem ec41470_3400_1g1_2488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) ec41470_3400_1g1_1839 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_1675 ec41470_3400_1g1_1839) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1815 p r ec41470_3400_1g1_1675 ec41470_3400_1g1_1839 Bool.false Bool.false (ec41470_3400_1g1_2478 p r)

private theorem ec41470_3400_1g1_2489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_900 ec41470_3400_1g1_1308) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2313 p r (ec41470_3400_1g1_2441 p r)

private theorem ec41470_3400_1g1_2490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_513 p r) ec41470_3400_1g1_1417 → @LT.lt Real Real.instLT (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_513 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1407 ec41470_3400_1g1_1417) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2244 p r (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_513 p r) ec41470_3400_1g1_1407 ec41470_3400_1g1_1417 (ec41470_3400_1g1_2474 p r)

private theorem ec41470_3400_1g1_2491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_684 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 ec41470_3400_1g1_876) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2218 p r ec41470_3400_1g1_876 (ec41470_3400_1g1_684 p) (ec41470_3400_1g1_2147 p r) (ec41470_3400_1g1_2465 p r)

private theorem ec41470_3400_1g1_2493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_876 (ec41470_3400_1g1_2147 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_876 (ec41470_3400_1g1_684 p) (ec41470_3400_1g1_2147 p r) (ec41470_3400_1g1_2465 p r)

private theorem ec41470_3400_1g1_2497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_886 (ec41470_3400_1g1_2155 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_886 (ec41470_3400_1g1_684 p) (ec41470_3400_1g1_2155 p r) (ec41470_3400_1g1_2472 p r)

private theorem ec41470_3400_1g1_2498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_684 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_886) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_886 (ec41470_3400_1g1_684 p) (ec41470_3400_1g1_2155 p r) (ec41470_3400_1g1_2472 p r)

private theorem ec41470_3400_1g1_2505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (ec41470_3400_1g1_492 p) ec41470_3400_1g1_1651 → @Eq Real (ec41470_3400_1g1_684 p) (ec41470_3400_1g1_492 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1384 ec41470_3400_1g1_1651) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2232 p r (ec41470_3400_1g1_684 p) (ec41470_3400_1g1_492 p) ec41470_3400_1g1_1384 ec41470_3400_1g1_1651 (ec41470_3400_1g1_2491 p r)

private theorem ec41470_3400_1g1_2506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_492 p) ec41470_3400_1g1_1668 → @Eq Real (ec41470_3400_1g1_684 p) (ec41470_3400_1g1_492 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1404 ec41470_3400_1g1_1668) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2243 p r (ec41470_3400_1g1_684 p) (ec41470_3400_1g1_492 p) ec41470_3400_1g1_1404 ec41470_3400_1g1_1668 (ec41470_3400_1g1_2498 p r)

private theorem ec41470_3400_1g1_2508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_864 (ec41470_3400_1g1_2139 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_864 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_2139 p r) (ec41470_3400_1g1_2493 p r)

private theorem ec41470_3400_1g1_2513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_877 (ec41470_3400_1g1_2149 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_877 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_2149 p r) (ec41470_3400_1g1_2497 p r)

private theorem ec41470_3400_1g1_2525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (ec41470_3400_1g1_71 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_850) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_850 (ec41470_3400_1g1_71 p r) (ec41470_3400_1g1_2135 p r) (ec41470_3400_1g1_2508 p r)

private theorem ec41470_3400_1g1_2526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_71 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 ec41470_3400_1g1_850) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2218 p r ec41470_3400_1g1_850 (ec41470_3400_1g1_71 p r) (ec41470_3400_1g1_2135 p r) (ec41470_3400_1g1_2508 p r)

private theorem ec41470_3400_1g1_2527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_850 (ec41470_3400_1g1_2135 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_850 (ec41470_3400_1g1_71 p r) (ec41470_3400_1g1_2135 p r) (ec41470_3400_1g1_2508 p r)

private theorem ec41470_3400_1g1_2531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_868 (ec41470_3400_1g1_2142 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_868 (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_2142 p r) (ec41470_3400_1g1_2513 p r)

private theorem ec41470_3400_1g1_2532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_460 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_868) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_868 (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_2142 p r) (ec41470_3400_1g1_2513 p r)

private theorem ec41470_3400_1g1_2534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_513 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1392 ec41470_3400_1g1_1406) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2479 p r (ec41470_3400_1g1_2395 p r)

private theorem ec41470_3400_1g1_2541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1g1_71 p r))) (Nat.mul (nat_lit 65536) ec41470_3400_1g1_1369) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2228 p r (ec41470_3400_1g1_71 p r) ec41470_3400_1g1_1369 (nat_lit 65536) (ec41470_3400_1g1_2526 p r)

private theorem ec41470_3400_1g1_2543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_513 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1407 ec41470_3400_1g1_1417) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2490 p r (ec41470_3400_1g1_2408 p r)

private theorem ec41470_3400_1g1_2545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_836 (ec41470_3400_1g1_2130 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_836 (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_2130 p r) (ec41470_3400_1g1_2527 p r)

private theorem ec41470_3400_1g1_2546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_460 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 ec41470_3400_1g1_836) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2218 p r ec41470_3400_1g1_836 (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_2130 p r) (ec41470_3400_1g1_2527 p r)

private theorem ec41470_3400_1g1_2551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1g1_460 p))) (Nat.mul (nat_lit 65536) ec41470_3400_1g1_1389) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2245 p r (ec41470_3400_1g1_460 p) ec41470_3400_1g1_1389 (nat_lit 65536) (ec41470_3400_1g1_2532 p r)

private theorem ec41470_3400_1g1_2552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_46 p r) ec41470_3400_1g1_177) ec41470_3400_1g1_1475 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1g1_71 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_46 p r) ec41470_3400_1g1_177) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1376 ec41470_3400_1g1_1475) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2226 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1g1_71 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_46 p r) ec41470_3400_1g1_177) ec41470_3400_1g1_1376 ec41470_3400_1g1_1475 (ec41470_3400_1g1_2541 p r)

private theorem ec41470_3400_1g1_2560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_853 (ec41470_3400_1g1_2136 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_853 (ec41470_3400_1g1_461 p) (ec41470_3400_1g1_2136 p r) (ec41470_3400_1g1_2531 p r)

private theorem ec41470_3400_1g1_2562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (ec41470_3400_1g1_71 p r) ec41470_3400_1g1_1366 → @LT.lt Real Real.instLT (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_71 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1358 ec41470_3400_1g1_1366) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2226 p r (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_71 p r) ec41470_3400_1g1_1358 ec41470_3400_1g1_1366 (ec41470_3400_1g1_2546 p r)

private theorem ec41470_3400_1g1_2565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_430 p) ec41470_3400_1g1_177) ec41470_3400_1g1_1485 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1g1_460 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_430 p) ec41470_3400_1g1_177) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1396 ec41470_3400_1g1_1485) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2244 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1g1_460 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_430 p) ec41470_3400_1g1_177) ec41470_3400_1g1_1396 ec41470_3400_1g1_1485 (ec41470_3400_1g1_2551 p r)

private theorem ec41470_3400_1g1_2566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_829 (ec41470_3400_1g1_2126 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_829 (ec41470_3400_1g1_461 p) (ec41470_3400_1g1_2126 p r) (ec41470_3400_1g1_2545 p r)

private theorem ec41470_3400_1g1_2572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add ec41470_3400_1g1_1418 ec41470_3400_1g1_1482) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2471 p (ec41470_3400_1g1_2468 p)

private theorem ec41470_3400_1g1_2579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) ec41470_3400_1g1_1932 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1771 p) (Nat.add ec41470_3400_1g1_1841 ec41470_3400_1g1_1932) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_1781 p ec41470_3400_1g1_1841 ec41470_3400_1g1_1932 Bool.true Bool.false (ec41470_3400_1g1_2572 p)

private theorem ec41470_3400_1g1_2580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_166 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_838) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_838 (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_2132 p r) (ec41470_3400_1g1_2560 p r)

private theorem ec41470_3400_1g1_2581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_166 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_838) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_838 (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_2132 p r) (ec41470_3400_1g1_2560 p r)

private theorem ec41470_3400_1g1_2582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_838 (ec41470_3400_1g1_2132 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_838 (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_2132 p r) (ec41470_3400_1g1_2560 p r)

private theorem ec41470_3400_1g1_2586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_820 (ec41470_3400_1g1_2122 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_820 (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_2122 p r) (ec41470_3400_1g1_2566 p r)

private theorem ec41470_3400_1g1_2587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (ec41470_3400_1g1_166 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_820) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_820 (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_2122 p r) (ec41470_3400_1g1_2566 p r)

private theorem ec41470_3400_1g1_2588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_166 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 ec41470_3400_1g1_820) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2218 p r ec41470_3400_1g1_820 (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_2122 p r) (ec41470_3400_1g1_2566 p r)

private theorem ec41470_3400_1g1_2589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_91 p r) ec41470_3400_1g1_1132 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_91 p r)) (Nat.add ec41470_3400_1g1_1364 ec41470_3400_1g1_1132) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2252 p r (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_91 p r) ec41470_3400_1g1_1364 ec41470_3400_1g1_1132 (ec41470_3400_1g1_2581 p r)

private theorem ec41470_3400_1g1_2600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_1439 ec41470_3400_1g1_1516) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2477 p r (ec41470_3400_1g1_2489 p r)

private theorem ec41470_3400_1g1_2601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_818 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_832) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_832 (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_2125 p r) (ec41470_3400_1g1_2582 p r)

private theorem ec41470_3400_1g1_2602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_832 (ec41470_3400_1g1_2125 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_832 (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_2125 p r) (ec41470_3400_1g1_2582 p r)

private theorem ec41470_3400_1g1_2603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_818 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_832) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_832 (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_2125 p r) (ec41470_3400_1g1_2582 p r)

private theorem ec41470_3400_1g1_2604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (ec41470_3400_1g1_91 p r) ec41470_3400_1g1_1119 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_91 p r)) (Nat.add ec41470_3400_1g1_1335 ec41470_3400_1g1_1119) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2223 p r (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_91 p r) ec41470_3400_1g1_1335 ec41470_3400_1g1_1119 (ec41470_3400_1g1_2587 p r)

private theorem ec41470_3400_1g1_2605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) ec41470_3400_1g1_1959 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1810 p r) (Nat.add ec41470_3400_1g1_1859 ec41470_3400_1g1_1959) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_1815 p r ec41470_3400_1g1_1859 ec41470_3400_1g1_1959 Bool.true Bool.false (ec41470_3400_1g1_2600 p r)

private theorem ec41470_3400_1g1_2608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_808 (ec41470_3400_1g1_2115 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_808 (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_2115 p r) (ec41470_3400_1g1_2586 p r)

private theorem ec41470_3400_1g1_2609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_818 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 ec41470_3400_1g1_808) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2218 p r ec41470_3400_1g1_808 (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_2115 p r) (ec41470_3400_1g1_2586 p r)

private theorem ec41470_3400_1g1_2610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (ec41470_3400_1g1_818 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_808) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_808 (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_2115 p r) (ec41470_3400_1g1_2586 p r)

private theorem ec41470_3400_1g1_2619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_166 p)) ec41470_3400_1g1_1363 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_166 p))) (Nat.add ec41470_3400_1g1_1359 ec41470_3400_1g1_1363) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2251 p r (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_166 p) ec41470_3400_1g1_1359 ec41470_3400_1g1_1363 (ec41470_3400_1g1_2601 p r)

private theorem ec41470_3400_1g1_2620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_822 (ec41470_3400_1g1_2117 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_822 (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_2117 p r) (ec41470_3400_1g1_2602 p r)

private theorem ec41470_3400_1g1_2621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_883 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_822) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_822 (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_2117 p r) (ec41470_3400_1g1_2602 p r)

private theorem ec41470_3400_1g1_2623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_166 p)) ec41470_3400_1g1_1339 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_166 p))) (Nat.add ec41470_3400_1g1_1319 ec41470_3400_1g1_1339) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2230 p r (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_166 p) ec41470_3400_1g1_1319 ec41470_3400_1g1_1339 (ec41470_3400_1g1_2609 p r)

private theorem ec41470_3400_1g1_2627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_799 (ec41470_3400_1g1_2104 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_799 (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_2104 p r) (ec41470_3400_1g1_2608 p r)

private theorem ec41470_3400_1g1_2628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (ec41470_3400_1g1_883 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_799) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_799 (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_2104 p r) (ec41470_3400_1g1_2608 p r)

private theorem ec41470_3400_1g1_2637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_815 (ec41470_3400_1g1_2110 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_815 (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_2110 p r) (ec41470_3400_1g1_2620 p r)

private theorem ec41470_3400_1g1_2638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_743 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_815) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_815 (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_2110 p r) (ec41470_3400_1g1_2620 p r)

private theorem ec41470_3400_1g1_2639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_743 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_815) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_815 (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_2110 p r) (ec41470_3400_1g1_2620 p r)

private theorem ec41470_3400_1g1_2648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (ec41470_3400_1g1_743 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_784) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_784 (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_2090 p r) (ec41470_3400_1g1_2627 p r)

private theorem ec41470_3400_1g1_2649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_743 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 ec41470_3400_1g1_784) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2218 p r ec41470_3400_1g1_784 (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_2090 p r) (ec41470_3400_1g1_2627 p r)

private theorem ec41470_3400_1g1_2650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_784 (ec41470_3400_1g1_2090 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_784 (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_2090 p r) (ec41470_3400_1g1_2627 p r)

private theorem ec41470_3400_1g1_2655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_818 p) ec41470_3400_1g1_1354 → @Eq Real (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_743 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1338 ec41470_3400_1g1_1354) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2247 p r (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_818 p) ec41470_3400_1g1_1338 ec41470_3400_1g1_1354 (ec41470_3400_1g1_2639 p r)

private theorem ec41470_3400_1g1_2658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (ec41470_3400_1g1_818 p) ec41470_3400_1g1_1322 → @Eq Real (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_743 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1304 ec41470_3400_1g1_1322) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2229 p r (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_818 p) ec41470_3400_1g1_1304 ec41470_3400_1g1_1322 (ec41470_3400_1g1_2649 p r)

private theorem ec41470_3400_1g1_2659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_63 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_806) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_806 (ec41470_3400_1g1_63 p) (ec41470_3400_1g1_2107 p r) (ec41470_3400_1g1_2637 p r)

private theorem ec41470_3400_1g1_2661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_806 (ec41470_3400_1g1_2107 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_806 (ec41470_3400_1g1_63 p) (ec41470_3400_1g1_2107 p r) (ec41470_3400_1g1_2637 p r)

private theorem ec41470_3400_1g1_2669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_781 (ec41470_3400_1g1_2086 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_781 (ec41470_3400_1g1_63 p) (ec41470_3400_1g1_2086 p r) (ec41470_3400_1g1_2650 p r)

private theorem ec41470_3400_1g1_2670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (ec41470_3400_1g1_63 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_781) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_781 (ec41470_3400_1g1_63 p) (ec41470_3400_1g1_2086 p r) (ec41470_3400_1g1_2650 p r)

private theorem ec41470_3400_1g1_2686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_434 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_787) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_787 (ec41470_3400_1g1_434 p) (ec41470_3400_1g1_2099 p r) (ec41470_3400_1g1_2661 p r)

private theorem ec41470_3400_1g1_2687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_787 (ec41470_3400_1g1_2099 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_787 (ec41470_3400_1g1_434 p) (ec41470_3400_1g1_2099 p r) (ec41470_3400_1g1_2661 p r)

private theorem ec41470_3400_1g1_2688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (ec41470_3400_1g1_434 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_769) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_769 (ec41470_3400_1g1_434 p) (ec41470_3400_1g1_2078 p r) (ec41470_3400_1g1_2669 p r)

private theorem ec41470_3400_1g1_2690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_769 (ec41470_3400_1g1_2078 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_769 (ec41470_3400_1g1_434 p) (ec41470_3400_1g1_2078 p r) (ec41470_3400_1g1_2669 p r)

private theorem ec41470_3400_1g1_2699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_177 ec41470_3400_1g1_995 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_434 p) ec41470_3400_1g1_177) (Nat.add ec41470_3400_1g1_1310 ec41470_3400_1g1_995) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2252 p r (ec41470_3400_1g1_434 p) ec41470_3400_1g1_177 ec41470_3400_1g1_1310 ec41470_3400_1g1_995 (ec41470_3400_1g1_2686 p r)

private theorem ec41470_3400_1g1_2707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_177 ec41470_3400_1g1_974 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_434 p) ec41470_3400_1g1_177) (Nat.add ec41470_3400_1g1_1284 ec41470_3400_1g1_974) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2223 p r (ec41470_3400_1g1_434 p) ec41470_3400_1g1_177 ec41470_3400_1g1_1284 ec41470_3400_1g1_974 (ec41470_3400_1g1_2688 p r)

private theorem ec41470_3400_1g1_2710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_473 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_778) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_778 (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_2088 p r) (ec41470_3400_1g1_2687 p r)

private theorem ec41470_3400_1g1_2711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_778 (ec41470_3400_1g1_2088 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_778 (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_2088 p r) (ec41470_3400_1g1_2687 p r)

private theorem ec41470_3400_1g1_2712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_473 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 ec41470_3400_1g1_750) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2218 p r ec41470_3400_1g1_750 (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_2072 p r) (ec41470_3400_1g1_2690 p r)

private theorem ec41470_3400_1g1_2714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_750 (ec41470_3400_1g1_2072 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_750 (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_2072 p r) (ec41470_3400_1g1_2690 p r)

private theorem ec41470_3400_1g1_2723 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_63 p) ec41470_3400_1g1_1330 → @LE.le Real Real.instLE (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_63 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1299 ec41470_3400_1g1_1330) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2249 p r (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_63 p) ec41470_3400_1g1_1299 ec41470_3400_1g1_1330 (ec41470_3400_1g1_2710 p r)

private theorem ec41470_3400_1g1_2724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (ec41470_3400_1g1_63 p) ec41470_3400_1g1_1292 → @LE.le Real Real.instLE (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_63 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1273 ec41470_3400_1g1_1292) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2225 p r (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_63 p) ec41470_3400_1g1_1273 ec41470_3400_1g1_1292 (ec41470_3400_1g1_2712 p r)

private theorem ec41470_3400_1g1_2726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_731) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_731 (ec41470_3400_1g1_432 p) (ec41470_3400_1g1_2064 p r) (ec41470_3400_1g1_2714 p r)

private theorem ec41470_3400_1g1_2727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_731 (ec41470_3400_1g1_2064 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_731 (ec41470_3400_1g1_432 p) (ec41470_3400_1g1_2064 p r) (ec41470_3400_1g1_2714 p r)

private theorem ec41470_3400_1g1_2728 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_774 (ec41470_3400_1g1_2079 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_774 (ec41470_3400_1g1_432 p) (ec41470_3400_1g1_2079 p r) (ec41470_3400_1g1_2711 p r)

private theorem ec41470_3400_1g1_2729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_774) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_774 (ec41470_3400_1g1_432 p) (ec41470_3400_1g1_2079 p r) (ec41470_3400_1g1_2711 p r)

private theorem ec41470_3400_1g1_2746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_71 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1358 ec41470_3400_1g1_1366) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2562 p r (ec41470_3400_1g1_2525 p r)

private theorem ec41470_3400_1g1_2751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_715 (ec41470_3400_1g1_2052 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_715 (ec41470_3400_1g1_99 p) (ec41470_3400_1g1_2052 p r) (ec41470_3400_1g1_2727 p r)

private theorem ec41470_3400_1g1_2753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_754 (ec41470_3400_1g1_2077 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_754 (ec41470_3400_1g1_99 p) (ec41470_3400_1g1_2077 p r) (ec41470_3400_1g1_2728 p r)

private theorem ec41470_3400_1g1_2768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_702 (ec41470_3400_1g1_2040 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_702 (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_2040 p r) (ec41470_3400_1g1_2751 p r)

private theorem ec41470_3400_1g1_2770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_480 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 ec41470_3400_1g1_702) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2218 p r ec41470_3400_1g1_702 (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_2040 p r) (ec41470_3400_1g1_2751 p r)

private theorem ec41470_3400_1g1_2772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_732 (ec41470_3400_1g1_2069 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_732 (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_2069 p r) (ec41470_3400_1g1_2753 p r)

private theorem ec41470_3400_1g1_2773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_480 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_732) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_732 (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_2069 p r) (ec41470_3400_1g1_2753 p r)

private theorem ec41470_3400_1g1_2786 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (ec41470_3400_1g1_161 p) ec41470_3400_1g1_1053 → @LE.le Real Real.instLE (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_161 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1241 ec41470_3400_1g1_1053) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2225 p r (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_161 p) ec41470_3400_1g1_1241 ec41470_3400_1g1_1053 (ec41470_3400_1g1_2770 p r)

private theorem ec41470_3400_1g1_2793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_699 (ec41470_3400_1g1_2035 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_699 ec41470_3400_1g1_67 (ec41470_3400_1g1_2035 p r) (ec41470_3400_1g1_2768 p r)

private theorem ec41470_3400_1g1_2794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) ec41470_3400_1g1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_699) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_699 ec41470_3400_1g1_67 (ec41470_3400_1g1_2035 p r) (ec41470_3400_1g1_2768 p r)

private theorem ec41470_3400_1g1_2796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_161 p) ec41470_3400_1g1_1058 → @LE.le Real Real.instLE (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_161 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1274 ec41470_3400_1g1_1058) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2249 p r (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_161 p) ec41470_3400_1g1_1274 ec41470_3400_1g1_1058 (ec41470_3400_1g1_2773 p r)

private theorem ec41470_3400_1g1_2799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) ec41470_3400_1g1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_717) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_717 ec41470_3400_1g1_67 (ec41470_3400_1g1_2058 p r) (ec41470_3400_1g1_2772 p r)

private theorem ec41470_3400_1g1_2800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_717 (ec41470_3400_1g1_2058 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_717 ec41470_3400_1g1_67 (ec41470_3400_1g1_2058 p r) (ec41470_3400_1g1_2772 p r)

private theorem ec41470_3400_1g1_2801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_67) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_717) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_717 ec41470_3400_1g1_67 (ec41470_3400_1g1_2058 p r) (ec41470_3400_1g1_2772 p r)

private theorem ec41470_3400_1g1_2816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_46 p r))) (Nat.mul (nat_lit 256) ec41470_3400_1g1_1172) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (Nat.add ec41470_3400_1g1_2356 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec41470_3400_1g1_1172) ec41470_3400_1g1_1260)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) ec41470_3400_1g1_2356 s → @LE.le Real Real.instLE (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_46 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2405 p r (ec41470_3400_1g1_2726 p r)

private theorem ec41470_3400_1g1_2824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_687 p))) (Nat.mul (nat_lit 256) ec41470_3400_1g1_1208) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (Nat.add ec41470_3400_1g1_2362 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec41470_3400_1g1_1208) ec41470_3400_1g1_1291)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) ec41470_3400_1g1_2362 s → @LE.le Real Real.instLE (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_687 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2417 p r (ec41470_3400_1g1_2729 p r)

private theorem ec41470_3400_1g1_2826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (ec41470_3400_1g1_173 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_683) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_683 (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_2025 p r) (ec41470_3400_1g1_2793 p r)

private theorem ec41470_3400_1g1_2827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_683 (ec41470_3400_1g1_2025 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_683 (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_2025 p r) (ec41470_3400_1g1_2793 p r)

private theorem ec41470_3400_1g1_2832 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_120 ec41470_3400_1g1_1158 → @Eq Real ec41470_3400_1g1_67 ec41470_3400_1g1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1262 ec41470_3400_1g1_1158) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2243 p r ec41470_3400_1g1_67 ec41470_3400_1g1_120 ec41470_3400_1g1_1262 ec41470_3400_1g1_1158 (ec41470_3400_1g1_2801 p r)

private theorem ec41470_3400_1g1_2843 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_708 (ec41470_3400_1g1_2048 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_708 (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_2048 p r) (ec41470_3400_1g1_2800 p r)

private theorem ec41470_3400_1g1_2845 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_173 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_708) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_708 (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_2048 p r) (ec41470_3400_1g1_2800 p r)

private theorem ec41470_3400_1g1_2850 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_67 ec41470_3400_1g1_1232 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_173 p) ec41470_3400_1g1_67) (Nat.add ec41470_3400_1g1_1226 ec41470_3400_1g1_1232) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2223 p r (ec41470_3400_1g1_173 p) ec41470_3400_1g1_67 ec41470_3400_1g1_1226 ec41470_3400_1g1_1232 (ec41470_3400_1g1_2826 p r)

private theorem ec41470_3400_1g1_2855 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_668 (ec41470_3400_1g1_2018 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_668 (ec41470_3400_1g1_180 p) (ec41470_3400_1g1_2018 p r) (ec41470_3400_1g1_2827 p r)

private theorem ec41470_3400_1g1_2866 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_67 ec41470_3400_1g1_1259 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_173 p) ec41470_3400_1g1_67) (Nat.add ec41470_3400_1g1_1258 ec41470_3400_1g1_1259) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2252 p r (ec41470_3400_1g1_173 p) ec41470_3400_1g1_67 ec41470_3400_1g1_1258 ec41470_3400_1g1_1259 (ec41470_3400_1g1_2845 p r)

private theorem ec41470_3400_1g1_2870 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_696 (ec41470_3400_1g1_2039 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_696 (ec41470_3400_1g1_180 p) (ec41470_3400_1g1_2039 p r) (ec41470_3400_1g1_2843 p r)

private theorem ec41470_3400_1g1_2876 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_652 (ec41470_3400_1g1_2012 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_652 (ec41470_3400_1g1_417 p) (ec41470_3400_1g1_2012 p r) (ec41470_3400_1g1_2855 p r)

private theorem ec41470_3400_1g1_2878 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_417 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 ec41470_3400_1g1_652) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2218 p r ec41470_3400_1g1_652 (ec41470_3400_1g1_417 p) (ec41470_3400_1g1_2012 p r) (ec41470_3400_1g1_2855 p r)

private theorem ec41470_3400_1g1_2888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_417 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_686) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_686 (ec41470_3400_1g1_417 p) (ec41470_3400_1g1_2034 p r) (ec41470_3400_1g1_2870 p r)

private theorem ec41470_3400_1g1_2890 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_686 (ec41470_3400_1g1_2034 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_686 (ec41470_3400_1g1_417 p) (ec41470_3400_1g1_2034 p r) (ec41470_3400_1g1_2870 p r)

private theorem ec41470_3400_1g1_2901 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_162 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 ec41470_3400_1g1_636) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2218 p r ec41470_3400_1g1_636 (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_2005 p r) (ec41470_3400_1g1_2876 p r)

private theorem ec41470_3400_1g1_2903 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_636 (ec41470_3400_1g1_2005 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_636 (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_2005 p r) (ec41470_3400_1g1_2876 p r)

private theorem ec41470_3400_1g1_2904 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_166 p))) (Nat.add ec41470_3400_1g1_1359 ec41470_3400_1g1_1363) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2619 p r (ec41470_3400_1g1_2580 p r)

private theorem ec41470_3400_1g1_2907 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_162 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_671) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_671 (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_2024 p r) (ec41470_3400_1g1_2890 p r)

private theorem ec41470_3400_1g1_2909 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_671 (ec41470_3400_1g1_2024 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_671 (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_2024 p r) (ec41470_3400_1g1_2890 p r)

private theorem ec41470_3400_1g1_2920 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_417 p)) ec41470_3400_1g1_1211 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_417 p))) (Nat.add ec41470_3400_1g1_1198 ec41470_3400_1g1_1211) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2230 p r (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_417 p) ec41470_3400_1g1_1198 ec41470_3400_1g1_1211 (ec41470_3400_1g1_2901 p r)

private theorem ec41470_3400_1g1_2923 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_622 (ec41470_3400_1g1_1989 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_622 (ec41470_3400_1g1_467 p) (ec41470_3400_1g1_1989 p r) (ec41470_3400_1g1_2903 p r)

private theorem ec41470_3400_1g1_2924 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_883 p) ec41470_3400_1g1_1351 → @Eq Real (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_859 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1736 ec41470_3400_1g1_1351) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2247 p r (ec41470_3400_1g1_859 p) (ec41470_3400_1g1_883 p) ec41470_3400_1g1_1736 ec41470_3400_1g1_1351 (ec41470_3400_1g1_2904 p r)

private theorem ec41470_3400_1g1_2925 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_166 p))) (Nat.add ec41470_3400_1g1_1319 ec41470_3400_1g1_1339) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2623 p r (ec41470_3400_1g1_2588 p r)

private theorem ec41470_3400_1g1_2928 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_417 p)) ec41470_3400_1g1_1237 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_417 p))) (Nat.add ec41470_3400_1g1_1225 ec41470_3400_1g1_1237) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2251 p r (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_417 p) ec41470_3400_1g1_1225 ec41470_3400_1g1_1237 (ec41470_3400_1g1_2907 p r)

private theorem ec41470_3400_1g1_2936 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_651 (ec41470_3400_1g1_2017 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_651 (ec41470_3400_1g1_467 p) (ec41470_3400_1g1_2017 p r) (ec41470_3400_1g1_2909 p r)

private theorem ec41470_3400_1g1_2946 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_578 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 ec41470_3400_1g1_599) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2218 p r ec41470_3400_1g1_599 (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_1974 p r) (ec41470_3400_1g1_2923 p r)

private theorem ec41470_3400_1g1_2947 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_599 (ec41470_3400_1g1_1974 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_599 (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_1974 p r) (ec41470_3400_1g1_2923 p r)

private theorem ec41470_3400_1g1_2949 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (ec41470_3400_1g1_883 p) ec41470_3400_1g1_1313 → @Eq Real (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_859 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1710 ec41470_3400_1g1_1313) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2229 p r (ec41470_3400_1g1_859 p) (ec41470_3400_1g1_883 p) ec41470_3400_1g1_1710 ec41470_3400_1g1_1313 (ec41470_3400_1g1_2925 p r)

private theorem ec41470_3400_1g1_2962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_687 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_646) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_646 (ec41470_3400_1g1_687 p) (ec41470_3400_1g1_2004 p r) (ec41470_3400_1g1_2936 p r)

private theorem ec41470_3400_1g1_2963 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_646 (ec41470_3400_1g1_2004 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_646 (ec41470_3400_1g1_687 p) (ec41470_3400_1g1_2004 p r) (ec41470_3400_1g1_2936 p r)

private theorem ec41470_3400_1g1_2965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (ec41470_3400_1g1_304 p) ec41470_3400_1g1_1608 → @Eq Real (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_304 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1177 ec41470_3400_1g1_1608) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2232 p r (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_304 p) ec41470_3400_1g1_1177 ec41470_3400_1g1_1608 (ec41470_3400_1g1_2946 p r)

private theorem ec41470_3400_1g1_2968 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (ec41470_3400_1g1_46 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_582) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_582 (ec41470_3400_1g1_46 p r) (ec41470_3400_1g1_1960 p r) (ec41470_3400_1g1_2947 p r)

private theorem ec41470_3400_1g1_2969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_582 (ec41470_3400_1g1_1960 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_582 (ec41470_3400_1g1_46 p r) (ec41470_3400_1g1_1960 p r) (ec41470_3400_1g1_2947 p r)

private theorem ec41470_3400_1g1_2970 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_46 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 ec41470_3400_1g1_582) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2218 p r ec41470_3400_1g1_582 (ec41470_3400_1g1_46 p r) (ec41470_3400_1g1_1960 p r) (ec41470_3400_1g1_2947 p r)

private theorem ec41470_3400_1g1_2982 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_687 p))) (Nat.mul (nat_lit 256) ec41470_3400_1g1_1208) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2245 p r (ec41470_3400_1g1_687 p) ec41470_3400_1g1_1208 (nat_lit 256) (ec41470_3400_1g1_2962 p r)

private theorem ec41470_3400_1g1_2984 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_578 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_623) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_623 (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_1986 p r) (ec41470_3400_1g1_2963 p r)

private theorem ec41470_3400_1g1_2985 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_623 (ec41470_3400_1g1_1986 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_623 (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_1986 p r) (ec41470_3400_1g1_2963 p r)

private theorem ec41470_3400_1g1_2987 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_46 p r))) (Nat.mul (nat_lit 256) ec41470_3400_1g1_1172) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2228 p r (ec41470_3400_1g1_46 p r) ec41470_3400_1g1_1172 (nat_lit 256) (ec41470_3400_1g1_2970 p r)

private theorem ec41470_3400_1g1_2988 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_177 ec41470_3400_1g1_974 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_46 p r) ec41470_3400_1g1_177) (Nat.add ec41470_3400_1g1_1167 ec41470_3400_1g1_974) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2223 p r (ec41470_3400_1g1_46 p r) ec41470_3400_1g1_177 ec41470_3400_1g1_1167 ec41470_3400_1g1_974 (ec41470_3400_1g1_2968 p r)

private theorem ec41470_3400_1g1_2989 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_570 (ec41470_3400_1g1_1947 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_570 (ec41470_3400_1g1_576 p) (ec41470_3400_1g1_1947 p r) (ec41470_3400_1g1_2969 p r)

private theorem ec41470_3400_1g1_2991 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (ec41470_3400_1g1_576 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_570) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_570 (ec41470_3400_1g1_576 p) (ec41470_3400_1g1_1947 p r) (ec41470_3400_1g1_2969 p r)

private theorem ec41470_3400_1g1_3006 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_743 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1338 ec41470_3400_1g1_1354) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2655 p r (ec41470_3400_1g1_2603 p r)

private theorem ec41470_3400_1g1_3008 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_304 p) ec41470_3400_1g1_1642 → @Eq Real (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_304 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1197 ec41470_3400_1g1_1642) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2243 p r (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_304 p) ec41470_3400_1g1_1197 ec41470_3400_1g1_1642 (ec41470_3400_1g1_2984 p r)

private theorem ec41470_3400_1g1_3009 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1338 ec41470_3400_1g1_1354) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3006 p r (ec41470_3400_1g1_2098 p)

private theorem ec41470_3400_1g1_3010 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_608 (ec41470_3400_1g1_1980 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_608 (ec41470_3400_1g1_46 p r) (ec41470_3400_1g1_1980 p r) (ec41470_3400_1g1_2985 p r)

private theorem ec41470_3400_1g1_3012 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_46 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_608) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_608 (ec41470_3400_1g1_46 p r) (ec41470_3400_1g1_1980 p r) (ec41470_3400_1g1_2985 p r)

private theorem ec41470_3400_1g1_3016 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_554 (ec41470_3400_1g1_1934 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_554 (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_1934 p r) (ec41470_3400_1g1_2989 p r)

private theorem ec41470_3400_1g1_3027 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_743 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1304 ec41470_3400_1g1_1322) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2658 p r (ec41470_3400_1g1_2610 p r)

private theorem ec41470_3400_1g1_3034 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1304 ec41470_3400_1g1_1322) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3027 p r (ec41470_3400_1g1_2098 p)

private theorem ec41470_3400_1g1_3036 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1723) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1723 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3009 p r)

private theorem ec41470_3400_1g1_3037 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_430 p) ec41470_3400_1g1_1176 → @LE.le Real Real.instLE (ec41470_3400_1g1_46 p r) (ec41470_3400_1g1_430 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1187 ec41470_3400_1g1_1176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2249 p r (ec41470_3400_1g1_46 p r) (ec41470_3400_1g1_430 p) ec41470_3400_1g1_1187 ec41470_3400_1g1_1176 (ec41470_3400_1g1_3012 p r)

private theorem ec41470_3400_1g1_3041 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_528 (ec41470_3400_1g1_1918 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_528 ec41470_3400_1g1_61 (ec41470_3400_1g1_1918 p r) (ec41470_3400_1g1_3016 p r)

private theorem ec41470_3400_1g1_3042 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) ec41470_3400_1g1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_528) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_528 ec41470_3400_1g1_61 (ec41470_3400_1g1_1918 p r) (ec41470_3400_1g1_3016 p r)

private theorem ec41470_3400_1g1_3043 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_430 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_588) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_588 (ec41470_3400_1g1_430 p) (ec41470_3400_1g1_1961 p r) (ec41470_3400_1g1_3010 p r)

private theorem ec41470_3400_1g1_3045 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_588 (ec41470_3400_1g1_1961 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_588 (ec41470_3400_1g1_430 p) (ec41470_3400_1g1_1961 p r) (ec41470_3400_1g1_3010 p r)

private theorem ec41470_3400_1g1_3056 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1g1_1697) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2224 p r ec41470_3400_1g1_1697 Bool.false (nat_lit 22439526399) (ec41470_3400_1g1_3034 p r)

private theorem ec41470_3400_1g1_3057 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec41470_3400_1g1_61) (Nat.mul (nat_lit 1) ec41470_3400_1g1_1135) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2237 p r (nat_lit 1) (ec41470_3400_1g1_3042 p r)

private theorem ec41470_3400_1g1_3065 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_177 ec41470_3400_1g1_995 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_430 p) ec41470_3400_1g1_177) (Nat.add ec41470_3400_1g1_1176 ec41470_3400_1g1_995) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2252 p r (ec41470_3400_1g1_430 p) ec41470_3400_1g1_177 ec41470_3400_1g1_1176 ec41470_3400_1g1_995 (ec41470_3400_1g1_3043 p r)

private theorem ec41470_3400_1g1_3066 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_510 (ec41470_3400_1g1_1900 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_510 (ec41470_3400_1g1_504 p) (ec41470_3400_1g1_1900 p r) (ec41470_3400_1g1_3041 p r)

private theorem ec41470_3400_1g1_3068 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_504 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 ec41470_3400_1g1_510) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2218 p r ec41470_3400_1g1_510 (ec41470_3400_1g1_504 p) (ec41470_3400_1g1_1900 p r) (ec41470_3400_1g1_3041 p r)

private theorem ec41470_3400_1g1_3076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_573 (ec41470_3400_1g1_1946 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_573 (ec41470_3400_1g1_576 p) (ec41470_3400_1g1_1946 p r) (ec41470_3400_1g1_3045 p r)

private theorem ec41470_3400_1g1_3077 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_576 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_573) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_573 (ec41470_3400_1g1_576 p) (ec41470_3400_1g1_1946 p r) (ec41470_3400_1g1_3045 p r)

private theorem ec41470_3400_1g1_3078 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_1429 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1705 ec41470_3400_1g1_1429) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2227 p r ec41470_3400_1g1_1705 ec41470_3400_1g1_1429 Bool.false Bool.false (ec41470_3400_1g1_3056 p r)

private theorem ec41470_3400_1g1_3079 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_57 ec41470_3400_1g1_1030 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1g1_129 ec41470_3400_1g1_57) (Nat.add ec41470_3400_1g1_1146 ec41470_3400_1g1_1030) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2223 p r ec41470_3400_1g1_129 ec41470_3400_1g1_57 ec41470_3400_1g1_1146 ec41470_3400_1g1_1030 (ec41470_3400_1g1_3057 p r)

private theorem ec41470_3400_1g1_3091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_477 (ec41470_3400_1g1_1881 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_477 (ec41470_3400_1g1_91 p r) (ec41470_3400_1g1_1881 p r) (ec41470_3400_1g1_3066 p r)

private theorem ec41470_3400_1g1_3092 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (ec41470_3400_1g1_91 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_477) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_477 (ec41470_3400_1g1_91 p r) (ec41470_3400_1g1_1881 p r) (ec41470_3400_1g1_3066 p r)

private theorem ec41470_3400_1g1_3094 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_551 (ec41470_3400_1g1_1933 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_551 (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_1933 p r) (ec41470_3400_1g1_3076 p r)

private theorem ec41470_3400_1g1_3107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_450 (ec41470_3400_1g1_1836 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_450 (ec41470_3400_1g1_607 p) (ec41470_3400_1g1_1836 p r) (ec41470_3400_1g1_3091 p r)

private theorem ec41470_3400_1g1_3114 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) ec41470_3400_1g1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_521) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_521 ec41470_3400_1g1_61 (ec41470_3400_1g1_1919 p r) (ec41470_3400_1g1_3094 p r)

private theorem ec41470_3400_1g1_3116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_521 (ec41470_3400_1g1_1919 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_521 ec41470_3400_1g1_61 (ec41470_3400_1g1_1919 p r) (ec41470_3400_1g1_3094 p r)

private theorem ec41470_3400_1g1_3125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_422 (ec41470_3400_1g1_1722 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_422 (ec41470_3400_1g1_764 p) (ec41470_3400_1g1_1722 p r) (ec41470_3400_1g1_3107 p r)

private theorem ec41470_3400_1g1_3132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec41470_3400_1g1_61) (Nat.mul (nat_lit 3) ec41470_3400_1g1_1150) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2255 p r (nat_lit 3) (ec41470_3400_1g1_3114 p r)

private theorem ec41470_3400_1g1_3133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec41470_3400_1g1_61) (Nat.mul (nat_lit 1) ec41470_3400_1g1_1150) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2255 p r (nat_lit 1) (ec41470_3400_1g1_3114 p r)

private theorem ec41470_3400_1g1_3135 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_504 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_499) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_499 (ec41470_3400_1g1_504 p) (ec41470_3400_1g1_1899 p r) (ec41470_3400_1g1_3116 p r)

private theorem ec41470_3400_1g1_3136 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_499 (ec41470_3400_1g1_1899 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_499 (ec41470_3400_1g1_504 p) (ec41470_3400_1g1_1899 p r) (ec41470_3400_1g1_3116 p r)

private theorem ec41470_3400_1g1_3154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_390 (ec41470_3400_1g1_1441 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_390 (ec41470_3400_1g1_1025 p) (ec41470_3400_1g1_1441 p r) (ec41470_3400_1g1_3125 p r)

private theorem ec41470_3400_1g1_3160 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_57 ec41470_3400_1g1_1040 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1g1_129 ec41470_3400_1g1_57) (Nat.add ec41470_3400_1g1_1160 ec41470_3400_1g1_1040) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2252 p r ec41470_3400_1g1_129 ec41470_3400_1g1_57 ec41470_3400_1g1_1160 ec41470_3400_1g1_1040 (ec41470_3400_1g1_3133 p r)

private theorem ec41470_3400_1g1_3169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_481 (ec41470_3400_1g1_1882 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_481 (ec41470_3400_1g1_91 p r) (ec41470_3400_1g1_1882 p r) (ec41470_3400_1g1_3136 p r)

private theorem ec41470_3400_1g1_3171 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_91 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_481) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_481 (ec41470_3400_1g1_91 p r) (ec41470_3400_1g1_1882 p r) (ec41470_3400_1g1_3136 p r)

private theorem ec41470_3400_1g1_3175 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_463 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 ec41470_3400_1g1_365) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2218 p r ec41470_3400_1g1_365 (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_1332 p r) (ec41470_3400_1g1_3154 p r)

private theorem ec41470_3400_1g1_3176 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_365 (ec41470_3400_1g1_1332 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_365 (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_1332 p r) (ec41470_3400_1g1_3154 p r)

private theorem ec41470_3400_1g1_3193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_447 (ec41470_3400_1g1_1838 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_447 (ec41470_3400_1g1_607 p) (ec41470_3400_1g1_1838 p r) (ec41470_3400_1g1_3169 p r)

private theorem ec41470_3400_1g1_3201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (ec41470_3400_1g1_161 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_340) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_340 (ec41470_3400_1g1_161 p) (ec41470_3400_1g1_1214 p r) (ec41470_3400_1g1_3176 p r)

private theorem ec41470_3400_1g1_3202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_340 (ec41470_3400_1g1_1214 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_340 (ec41470_3400_1g1_161 p) (ec41470_3400_1g1_1214 p r) (ec41470_3400_1g1_3176 p r)

private theorem ec41470_3400_1g1_3203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_63 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1299 ec41470_3400_1g1_1330) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2723 p r (ec41470_3400_1g1_2659 p r)

private theorem ec41470_3400_1g1_3204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_504 p)) ec41470_3400_1g1_1126 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_504 p))) (Nat.add ec41470_3400_1g1_1059 ec41470_3400_1g1_1126) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2230 p r (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_504 p) ec41470_3400_1g1_1059 ec41470_3400_1g1_1126 (ec41470_3400_1g1_3175 p r)

private theorem ec41470_3400_1g1_3205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1299 ec41470_3400_1g1_1330) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3203 p r (ec41470_3400_1g1_722 p)

private theorem ec41470_3400_1g1_3206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_427 p) ec41470_3400_1g1_61) (Nat.add ec41470_3400_1g1_1403 ec41470_3400_1g1_1135) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2453 p r (ec41470_3400_1g1_3042 p r)

private theorem ec41470_3400_1g1_3218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_63 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1273 ec41470_3400_1g1_1292) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2724 p r (ec41470_3400_1g1_2670 p r)

private theorem ec41470_3400_1g1_3219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1273 ec41470_3400_1g1_1292) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3218 p r (ec41470_3400_1g1_722 p)

private theorem ec41470_3400_1g1_3224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_419 (ec41470_3400_1g1_1721 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_419 (ec41470_3400_1g1_764 p) (ec41470_3400_1g1_1721 p r) (ec41470_3400_1g1_3193 p r)

private theorem ec41470_3400_1g1_3229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) ec41470_3400_1g1_420 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_323) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_323 ec41470_3400_1g1_420 (ec41470_3400_1g1_1005 p r) (ec41470_3400_1g1_3202 p r)

private theorem ec41470_3400_1g1_3230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_323 (ec41470_3400_1g1_1005 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_323 ec41470_3400_1g1_420 (ec41470_3400_1g1_1005 p r) (ec41470_3400_1g1_3202 p r)

private theorem ec41470_3400_1g1_3240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 40166752255999)) ec41470_3400_1g1_1694) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1694 Bool.false (nat_lit 40166752255999) (ec41470_3400_1g1_3205 p r)

private theorem ec41470_3400_1g1_3248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.mul (Nat.succ (nat_lit 20083376127999)) ec41470_3400_1g1_1662) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2224 p r ec41470_3400_1g1_1662 Bool.false (nat_lit 20083376127999) (ec41470_3400_1g1_3219 p r)

private theorem ec41470_3400_1g1_3263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_386 (ec41470_3400_1g1_1442 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_386 (ec41470_3400_1g1_1025 p) (ec41470_3400_1g1_1442 p r) (ec41470_3400_1g1_3224 p r)

private theorem ec41470_3400_1g1_3271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) ec41470_3400_1g1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_249) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_249 ec41470_3400_1g1_57 (ec41470_3400_1g1_891 p r) (ec41470_3400_1g1_3230 p r)

private theorem ec41470_3400_1g1_3272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_249 (ec41470_3400_1g1_891 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_249 ec41470_3400_1g1_57 (ec41470_3400_1g1_891 p r) (ec41470_3400_1g1_3230 p r)

private theorem ec41470_3400_1g1_3273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 ec41470_3400_1g1_249) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2218 p r ec41470_3400_1g1_249 ec41470_3400_1g1_57 (ec41470_3400_1g1_891 p r) (ec41470_3400_1g1_3230 p r)

private theorem ec41470_3400_1g1_3274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec41470_3400_1g1_420) (Nat.mul (nat_lit 406) ec41470_3400_1g1_1041) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2231 p r ec41470_3400_1g1_420 ec41470_3400_1g1_1041 (nat_lit 406) (ec41470_3400_1g1_3229 p r)

private theorem ec41470_3400_1g1_3291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1833 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1707 ec41470_3400_1g1_1833) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1707 ec41470_3400_1g1_1833 Bool.false Bool.true (ec41470_3400_1g1_3240 p r)

private theorem ec41470_3400_1g1_3294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_1765 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1674 ec41470_3400_1g1_1765) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2227 p r ec41470_3400_1g1_1674 ec41470_3400_1g1_1765 Bool.false Bool.true (ec41470_3400_1g1_3248 p r)

private theorem ec41470_3400_1g1_3301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_374 (ec41470_3400_1g1_1331 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_374 (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_1331 p r) (ec41470_3400_1g1_3263 p r)

private theorem ec41470_3400_1g1_3303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_463 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_374) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_374 (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_1331 p r) (ec41470_3400_1g1_3263 p r)

private theorem ec41470_3400_1g1_3305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_228 (ec41470_3400_1g1_677 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_228 (ec41470_3400_1g1_466 p) (ec41470_3400_1g1_677 p r) (ec41470_3400_1g1_3272 p r)

private theorem ec41470_3400_1g1_3306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 ec41470_3400_1g1_228) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2218 p r ec41470_3400_1g1_228 (ec41470_3400_1g1_466 p) (ec41470_3400_1g1_677 p r) (ec41470_3400_1g1_3272 p r)

private theorem ec41470_3400_1g1_3308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3400_1g1_57)) (Nat.mul (nat_lit 256) ec41470_3400_1g1_1033) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2228 p r ec41470_3400_1g1_57 ec41470_3400_1g1_1033 (nat_lit 256) (ec41470_3400_1g1_3273 p r)

private theorem ec41470_3400_1g1_3330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_343 (ec41470_3400_1g1_1213 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_343 (ec41470_3400_1g1_161 p) (ec41470_3400_1g1_1213 p r) (ec41470_3400_1g1_3301 p r)

private theorem ec41470_3400_1g1_3331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_161 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_343) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_343 (ec41470_3400_1g1_161 p) (ec41470_3400_1g1_1213 p r) (ec41470_3400_1g1_3301 p r)

private theorem ec41470_3400_1g1_3332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_163 (ec41470_3400_1g1_567 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_163 ec41470_3400_1g1_56 (ec41470_3400_1g1_567 p r) (ec41470_3400_1g1_3305 p r)

private theorem ec41470_3400_1g1_3333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) ec41470_3400_1g1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_163) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_163 ec41470_3400_1g1_56 (ec41470_3400_1g1_567 p r) (ec41470_3400_1g1_3305 p r)

private theorem ec41470_3400_1g1_3334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 ec41470_3400_1g1_163) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2218 p r ec41470_3400_1g1_163 ec41470_3400_1g1_56 (ec41470_3400_1g1_567 p r) (ec41470_3400_1g1_3305 p r)

private theorem ec41470_3400_1g1_3336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1g1_466 p))) (Nat.mul (nat_lit 65536) ec41470_3400_1g1_1023) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2228 p r (ec41470_3400_1g1_466 p) ec41470_3400_1g1_1023 (nat_lit 65536) (ec41470_3400_1g1_3306 p r)

private theorem ec41470_3400_1g1_3337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_504 p)) ec41470_3400_1g1_1140 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_504 p))) (Nat.add ec41470_3400_1g1_1078 ec41470_3400_1g1_1140) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2251 p r (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_504 p) ec41470_3400_1g1_1078 ec41470_3400_1g1_1140 (ec41470_3400_1g1_3303 p r)

private theorem ec41470_3400_1g1_3338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_443 ec41470_3400_1g1_1056 → @LE.le Real Real.instLE ec41470_3400_1g1_114 ec41470_3400_1g1_443 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1044 ec41470_3400_1g1_1056) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2225 p r ec41470_3400_1g1_114 ec41470_3400_1g1_443 ec41470_3400_1g1_1044 ec41470_3400_1g1_1056 (ec41470_3400_1g1_3308 p r)

private theorem ec41470_3400_1g1_3340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_427 p) ec41470_3400_1g1_61) (Nat.add ec41470_3400_1g1_1413 ec41470_3400_1g1_1150) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2461 p r (ec41470_3400_1g1_3114 p r)

private theorem ec41470_3400_1g1_3346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (ec41470_3400_1g1_127 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_96 (ec41470_3400_1g1_127 p r) ec41470_3400_1g1_405 (ec41470_3400_1g1_3332 p r)

private theorem ec41470_3400_1g1_3348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_96 ec41470_3400_1g1_405 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_96 (ec41470_3400_1g1_127 p r) ec41470_3400_1g1_405 (ec41470_3400_1g1_3332 p r)

private theorem ec41470_3400_1g1_3349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_56)) ec41470_3400_1g1_985 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2233 p r ec41470_3400_1g1_56 ec41470_3400_1g1_985 (ec41470_3400_1g1_3333 p r)

private theorem ec41470_3400_1g1_3352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_325 (ec41470_3400_1g1_1006 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_325 ec41470_3400_1g1_420 (ec41470_3400_1g1_1006 p r) (ec41470_3400_1g1_3330 p r)

private theorem ec41470_3400_1g1_3353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) ec41470_3400_1g1_420 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_325) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_325 ec41470_3400_1g1_420 (ec41470_3400_1g1_1006 p r) (ec41470_3400_1g1_3330 p r)

private theorem ec41470_3400_1g1_3354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_286 ec41470_3400_1g1_1476 → @Eq Real ec41470_3400_1g1_56 ec41470_3400_1g1_286 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_999 ec41470_3400_1g1_1476) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2232 p r ec41470_3400_1g1_56 ec41470_3400_1g1_286 ec41470_3400_1g1_999 ec41470_3400_1g1_1476 (ec41470_3400_1g1_3334 p r)

private theorem ec41470_3400_1g1_3355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (ec41470_3400_1g1_555 p) ec41470_3400_1g1_1532 → @LT.lt Real Real.instLT (ec41470_3400_1g1_482 p) (ec41470_3400_1g1_555 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1034 ec41470_3400_1g1_1532) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2226 p r (ec41470_3400_1g1_482 p) (ec41470_3400_1g1_555 p) ec41470_3400_1g1_1034 ec41470_3400_1g1_1532 (ec41470_3400_1g1_3336 p r)

private theorem ec41470_3400_1g1_3359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) ec41470_3400_1g1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 ec41470_3400_1g1_45) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r ec41470_3400_1g1_45 ec41470_3400_1g1_124 ec41470_3400_1g1_234 (ec41470_3400_1g1_3348 p r)

private theorem ec41470_3400_1g1_3360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_927 ec41470_3400_1g1_45) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2218 p r ec41470_3400_1g1_45 ec41470_3400_1g1_124 ec41470_3400_1g1_234 (ec41470_3400_1g1_3348 p r)

private theorem ec41470_3400_1g1_3361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r) ec41470_3400_1g1_45 ec41470_3400_1g1_234 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2220 p r ec41470_3400_1g1_45 ec41470_3400_1g1_124 ec41470_3400_1g1_234 (ec41470_3400_1g1_3348 p r)

private theorem ec41470_3400_1g1_3364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_60 ec41470_3400_1g1_938 → @Eq Real ec41470_3400_1g1_60 ec41470_3400_1g1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_985 ec41470_3400_1g1_938) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2229 p r ec41470_3400_1g1_88 ec41470_3400_1g1_60 ec41470_3400_1g1_985 ec41470_3400_1g1_938 (ec41470_3400_1g1_3349 p r)

private theorem ec41470_3400_1g1_3367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_264) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_264 ec41470_3400_1g1_57 (ec41470_3400_1g1_890 p r) (ec41470_3400_1g1_3352 p r)

private theorem ec41470_3400_1g1_3368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) ec41470_3400_1g1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_264) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_264 ec41470_3400_1g1_57 (ec41470_3400_1g1_890 p r) (ec41470_3400_1g1_3352 p r)

private theorem ec41470_3400_1g1_3369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_264 (ec41470_3400_1g1_890 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_264 ec41470_3400_1g1_57 (ec41470_3400_1g1_890 p r) (ec41470_3400_1g1_3352 p r)

private theorem ec41470_3400_1g1_3371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec41470_3400_1g1_420) (Nat.mul (nat_lit 406) ec41470_3400_1g1_1049) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2248 p r ec41470_3400_1g1_420 ec41470_3400_1g1_1049 (nat_lit 406) (ec41470_3400_1g1_3353 p r)

private theorem ec41470_3400_1g1_3377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) ec41470_3400_1g1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_927 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2221 p r (nat_lit 1) ec41470_3400_1g1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 971172477846844641477622008570871290291200)) (ec41470_3400_1g1_3361 p r)

private theorem ec41470_3400_1g1_3379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec41470_3400_1g1_124)) (Nat.mul (nat_lit 18446744073709551616) ec41470_3400_1g1_952) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2228 p r ec41470_3400_1g1_124 ec41470_3400_1g1_952 (nat_lit 18446744073709551616) (ec41470_3400_1g1_3360 p r)

private theorem ec41470_3400_1g1_3381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_3400_1g1_124) (Nat.mul (nat_lit 1048576) ec41470_3400_1g1_959) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2235 p r (nat_lit 1048576) (ec41470_3400_1g1_3359 p r)

private theorem ec41470_3400_1g1_3383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_211) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_211 (ec41470_3400_1g1_466 p) (ec41470_3400_1g1_676 p r) (ec41470_3400_1g1_3369 p r)

private theorem ec41470_3400_1g1_3384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_211 (ec41470_3400_1g1_676 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_211 (ec41470_3400_1g1_466 p) (ec41470_3400_1g1_676 p r) (ec41470_3400_1g1_3369 p r)

private theorem ec41470_3400_1g1_3386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3400_1g1_57)) (Nat.mul (nat_lit 256) ec41470_3400_1g1_1036) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2245 p r ec41470_3400_1g1_57 ec41470_3400_1g1_1036 (nat_lit 256) (ec41470_3400_1g1_3367 p r)

private theorem ec41470_3400_1g1_3392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_859 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1736 ec41470_3400_1g1_1351) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2924 p r (ec41470_3400_1g1_2621 p r)

private theorem ec41470_3400_1g1_3395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (ec41470_3400_1g1_432 p) ec41470_3400_1g1_1260 → @LT.lt Real Real.instLT ec41470_3400_1g1_175 (ec41470_3400_1g1_432 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_975 ec41470_3400_1g1_1260) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2226 p r ec41470_3400_1g1_175 (ec41470_3400_1g1_432 p) ec41470_3400_1g1_975 ec41470_3400_1g1_1260 (ec41470_3400_1g1_3379 p r)

private theorem ec41470_3400_1g1_3397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_164 (ec41470_3400_1g1_565 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_164 ec41470_3400_1g1_56 (ec41470_3400_1g1_565 p r) (ec41470_3400_1g1_3384 p r)

private theorem ec41470_3400_1g1_3398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) ec41470_3400_1g1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_164) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_164 ec41470_3400_1g1_56 (ec41470_3400_1g1_565 p r) (ec41470_3400_1g1_3384 p r)

private theorem ec41470_3400_1g1_3399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_164) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_164 ec41470_3400_1g1_56 (ec41470_3400_1g1_565 p r) (ec41470_3400_1g1_3384 p r)

private theorem ec41470_3400_1g1_3400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1g1_466 p))) (Nat.mul (nat_lit 65536) ec41470_3400_1g1_1031) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2245 p r (ec41470_3400_1g1_466 p) ec41470_3400_1g1_1031 (nat_lit 65536) (ec41470_3400_1g1_3383 p r)

private theorem ec41470_3400_1g1_3402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_443 ec41470_3400_1g1_1066 → @LE.le Real Real.instLE ec41470_3400_1g1_114 ec41470_3400_1g1_443 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1051 ec41470_3400_1g1_1066) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2249 p r ec41470_3400_1g1_114 ec41470_3400_1g1_443 ec41470_3400_1g1_1051 ec41470_3400_1g1_1066 (ec41470_3400_1g1_3386 p r)

private theorem ec41470_3400_1g1_3406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_376 p r) (ec41470_3400_1g1_127 p r)) (Nat.add ec41470_3400_1g1_1414 ec41470_3400_1g1_966) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2357 p r (ec41470_3400_1g1_3346 p r)

private theorem ec41470_3400_1g1_3411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1736 ec41470_3400_1g1_1351) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3392 p r (ec41470_3400_1g1_2263 p)

private theorem ec41470_3400_1g1_3413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_127 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_74) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_74 (ec41470_3400_1g1_127 p r) ec41470_3400_1g1_404 (ec41470_3400_1g1_3397 p r)

private theorem ec41470_3400_1g1_3414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_74 ec41470_3400_1g1_404 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_74 (ec41470_3400_1g1_127 p r) ec41470_3400_1g1_404 (ec41470_3400_1g1_3397 p r)

private theorem ec41470_3400_1g1_3415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_56)) ec41470_3400_1g1_1011 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2246 p r ec41470_3400_1g1_56 ec41470_3400_1g1_1011 (ec41470_3400_1g1_3398 p r)

private theorem ec41470_3400_1g1_3424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_286 ec41470_3400_1g1_1491 → @Eq Real ec41470_3400_1g1_56 ec41470_3400_1g1_286 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1015 ec41470_3400_1g1_1491) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2243 p r ec41470_3400_1g1_56 ec41470_3400_1g1_286 ec41470_3400_1g1_1015 ec41470_3400_1g1_1491 (ec41470_3400_1g1_3399 p r)

private theorem ec41470_3400_1g1_3425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_555 p) ec41470_3400_1g1_1552 → @LT.lt Real Real.instLT (ec41470_3400_1g1_482 p) (ec41470_3400_1g1_555 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1039 ec41470_3400_1g1_1552) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2244 p r (ec41470_3400_1g1_482 p) (ec41470_3400_1g1_555 p) ec41470_3400_1g1_1039 ec41470_3400_1g1_1552 (ec41470_3400_1g1_3400 p r)

private theorem ec41470_3400_1g1_3427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_859 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1710 ec41470_3400_1g1_1313) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2949 p r (ec41470_3400_1g1_2628 p r)

private theorem ec41470_3400_1g1_3431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_3 ec41470_3400_1g1_230 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_3 ec41470_3400_1g1_124 ec41470_3400_1g1_230 (ec41470_3400_1g1_3414 p r)

private theorem ec41470_3400_1g1_3432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) ec41470_3400_1g1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_3) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_3 ec41470_3400_1g1_124 ec41470_3400_1g1_230 (ec41470_3400_1g1_3414 p r)

private theorem ec41470_3400_1g1_3433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_3) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_3 ec41470_3400_1g1_124 ec41470_3400_1g1_230 (ec41470_3400_1g1_3414 p r)

private theorem ec41470_3400_1g1_3439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1896) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1896 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3411 p r)

private theorem ec41470_3400_1g1_3442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_60 ec41470_3400_1g1_954 → @Eq Real ec41470_3400_1g1_60 ec41470_3400_1g1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1011 ec41470_3400_1g1_954) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2247 p r ec41470_3400_1g1_88 ec41470_3400_1g1_60 ec41470_3400_1g1_1011 ec41470_3400_1g1_954 (ec41470_3400_1g1_3415 p r)

private theorem ec41470_3400_1g1_3446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1710 ec41470_3400_1g1_1313) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3427 p r (ec41470_3400_1g1_2263 p)

private theorem ec41470_3400_1g1_3453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) ec41470_3400_1g1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r (nat_lit 1) ec41470_3400_1g1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1942344955693695750710223629815464132684800)) (ec41470_3400_1g1_3431 p r)

private theorem ec41470_3400_1g1_3455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_3400_1g1_124) (Nat.mul (nat_lit 1048576) ec41470_3400_1g1_963) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2254 p r (nat_lit 1048576) (ec41470_3400_1g1_3432 p r)

private theorem ec41470_3400_1g1_3456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec41470_3400_1g1_124)) (Nat.mul (nat_lit 18446744073709551616) ec41470_3400_1g1_965) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2245 p r ec41470_3400_1g1_124 ec41470_3400_1g1_965 (nat_lit 18446744073709551616) (ec41470_3400_1g1_3433 p r)

private theorem ec41470_3400_1g1_3461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_684 p) (ec41470_3400_1g1_492 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1384 ec41470_3400_1g1_1651) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2505 p r (ec41470_3400_1g1_3206 p r)

private theorem ec41470_3400_1g1_3462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1384 ec41470_3400_1g1_1651) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3461 p r (ec41470_3400_1g1_1422 p)

private theorem ec41470_3400_1g1_3466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1g1_1885) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2224 p r ec41470_3400_1g1_1885 Bool.false (nat_lit 22439526399) (ec41470_3400_1g1_3446 p r)

private theorem ec41470_3400_1g1_3470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_432 p) ec41470_3400_1g1_1291 → @LT.lt Real Real.instLT ec41470_3400_1g1_175 (ec41470_3400_1g1_432 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_994 ec41470_3400_1g1_1291) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2244 p r ec41470_3400_1g1_175 (ec41470_3400_1g1_432 p) ec41470_3400_1g1_994 ec41470_3400_1g1_1291 (ec41470_3400_1g1_3456 p r)

private theorem ec41470_3400_1g1_3472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1g1_1879) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2224 p r ec41470_3400_1g1_1879 Bool.false (nat_lit 22439526399) (ec41470_3400_1g1_3462 p r)

private theorem ec41470_3400_1g1_3474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_376 p r) (ec41470_3400_1g1_127 p r)) (Nat.add ec41470_3400_1g1_1421 ec41470_3400_1g1_988) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2363 p r (ec41470_3400_1g1_3413 p r)

private theorem ec41470_3400_1g1_3478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_91 p r)) (Nat.add ec41470_3400_1g1_1335 ec41470_3400_1g1_1119) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2604 p r (ec41470_3400_1g1_3092 p r)

private theorem ec41470_3400_1g1_3483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_513 p r) (ec41470_3400_1g1_465 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1405 ec41470_3400_1g1_1597) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2423 p r (ec41470_3400_1g1_3406 p r)

private theorem ec41470_3400_1g1_3484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1405 ec41470_3400_1g1_1597) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3483 p r (ec41470_3400_1g1_1716 p r)

private theorem ec41470_3400_1g1_3487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_173 p) ec41470_3400_1g1_67) (Nat.add ec41470_3400_1g1_1226 ec41470_3400_1g1_1232) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2850 p r (ec41470_3400_1g1_2794 p r)

private theorem ec41470_3400_1g1_3492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1g1_1863) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2224 p r ec41470_3400_1g1_1863 Bool.false (nat_lit 22439526399) (ec41470_3400_1g1_3484 p r)

private theorem ec41470_3400_1g1_3493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_684 p) (ec41470_3400_1g1_492 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1404 ec41470_3400_1g1_1668) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2506 p r (ec41470_3400_1g1_3340 p r)

private theorem ec41470_3400_1g1_3495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1404 ec41470_3400_1g1_1668) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3493 p r (ec41470_3400_1g1_1422 p)

private theorem ec41470_3400_1g1_3496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_173 p) ec41470_3400_1g1_67) (Nat.add ec41470_3400_1g1_1258 ec41470_3400_1g1_1259) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2866 p r (ec41470_3400_1g1_2799 p r)

private theorem ec41470_3400_1g1_3506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1886) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1886 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3495 p r)

private theorem ec41470_3400_1g1_3507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_1827 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1865 ec41470_3400_1g1_1827) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2227 p r ec41470_3400_1g1_1865 ec41470_3400_1g1_1827 Bool.false Bool.false (ec41470_3400_1g1_3492 p r)

private theorem ec41470_3400_1g1_3509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_91 p r)) (Nat.add ec41470_3400_1g1_1364 ec41470_3400_1g1_1132) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2589 p r (ec41470_3400_1g1_3171 p r)

private theorem ec41470_3400_1g1_3516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_376 p r) (ec41470_3400_1g1_321 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1411 ec41470_3400_1g1_1601) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2358 p r (ec41470_3400_1g1_3478 p r)

private theorem ec41470_3400_1g1_3517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1411 ec41470_3400_1g1_1601) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3516 p r (ec41470_3400_1g1_1631 p r)

private theorem ec41470_3400_1g1_3521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1g1_1866) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2224 p r ec41470_3400_1g1_1866 Bool.false (nat_lit 22439526399) (ec41470_3400_1g1_3517 p r)

private theorem ec41470_3400_1g1_3522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_513 p r) (ec41470_3400_1g1_465 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1416 ec41470_3400_1g1_1617) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2427 p r (ec41470_3400_1g1_3474 p r)

private theorem ec41470_3400_1g1_3523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1416 ec41470_3400_1g1_1617) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3522 p r (ec41470_3400_1g1_1716 p r)

private theorem ec41470_3400_1g1_3530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1875) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1875 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3523 p r)

private theorem ec41470_3400_1g1_3531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_1992 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1869 ec41470_3400_1g1_1992) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2227 p r ec41470_3400_1g1_1869 ec41470_3400_1g1_1992 Bool.false Bool.false (ec41470_3400_1g1_3521 p r)

private theorem ec41470_3400_1g1_3535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_376 p r) (ec41470_3400_1g1_321 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1420 ec41470_3400_1g1_1632) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2365 p r (ec41470_3400_1g1_3509 p r)

private theorem ec41470_3400_1g1_3536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1420 ec41470_3400_1g1_1632) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3535 p r (ec41470_3400_1g1_1631 p r)

private theorem ec41470_3400_1g1_3539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1842 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1877 ec41470_3400_1g1_1842) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1877 ec41470_3400_1g1_1842 Bool.false Bool.false (ec41470_3400_1g1_3530 p r)

private theorem ec41470_3400_1g1_3541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1880) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1880 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3536 p r)

private theorem ec41470_3400_1g1_3542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_417 p))) (Nat.add ec41470_3400_1g1_1198 ec41470_3400_1g1_1211) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2920 p r (ec41470_3400_1g1_2878 p r)

private theorem ec41470_3400_1g1_3543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (Nat.add ec41470_3400_1g1_2356 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec41470_3400_1g1_1172) ec41470_3400_1g1_1260)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) ec41470_3400_1g1_2356 s → @LE.le Real Real.instLE (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_46 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2816 p r (ec41470_3400_1g1_2987 p r)

private theorem ec41470_3400_1g1_3544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (Nat.add ec41470_3400_1g1_2356 (Nat.mul (Nat.succ (nat_lit 87654424)) (Nat.add (Nat.mul (nat_lit 256) ec41470_3400_1g1_1172) ec41470_3400_1g1_1260)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) ec41470_3400_1g1_2356 s → @LE.le Real Real.instLE (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_46 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3543 p r (nat_lit 87654424)

private theorem ec41470_3400_1g1_3545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) ec41470_3400_1g1_2356 s → @LE.le Real Real.instLE (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_46 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3544 p r ((by decide +kernel))

private theorem ec41470_3400_1g1_3546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 971172477846844641477622008570871290291200) ec41470_3400_1g1_927 (ec41470_3400_1g1_2213 p r)) ec41470_3400_1g1_2356 Bool.true → @LE.le Real Real.instLE (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_46 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3545 p r Bool.true

private theorem ec41470_3400_1g1_3547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (Nat.add ec41470_3400_1g1_2362 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec41470_3400_1g1_1208) ec41470_3400_1g1_1291)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) ec41470_3400_1g1_2362 s → @LE.le Real Real.instLE (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_687 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2824 p r (ec41470_3400_1g1_2982 p r)

private theorem ec41470_3400_1g1_3548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (Nat.add ec41470_3400_1g1_2362 (Nat.mul (Nat.succ (nat_lit 87654424)) (Nat.add (Nat.mul (nat_lit 256) ec41470_3400_1g1_1208) ec41470_3400_1g1_1291)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) ec41470_3400_1g1_2362 s → @LE.le Real Real.instLE (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_687 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3547 p r (nat_lit 87654424)

private theorem ec41470_3400_1g1_3549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) ec41470_3400_1g1_2362 s → @LE.le Real Real.instLE (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_687 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3548 p r ((by decide +kernel))

private theorem ec41470_3400_1g1_3550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) ec41470_3400_1g1_2362 Bool.true → @LE.le Real Real.instLE (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1g1_687 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3549 p r Bool.true

private theorem ec41470_3400_1g1_3555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2000 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1884 ec41470_3400_1g1_2000) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1884 ec41470_3400_1g1_2000 Bool.false Bool.false (ec41470_3400_1g1_3541 p r)

private theorem ec41470_3400_1g1_3556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (ec41470_3400_1g1_576 p) ec41470_3400_1g1_1159 → @Eq Real (ec41470_3400_1g1_576 p) (ec41470_3400_1g1_519 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1574 ec41470_3400_1g1_1159) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2229 p r (ec41470_3400_1g1_519 p) (ec41470_3400_1g1_576 p) ec41470_3400_1g1_1574 ec41470_3400_1g1_1159 (ec41470_3400_1g1_3542 p r)

private theorem ec41470_3400_1g1_3557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_417 p))) (Nat.add ec41470_3400_1g1_1225 ec41470_3400_1g1_1237) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2928 p r (ec41470_3400_1g1_2888 p r)

private theorem ec41470_3400_1g1_3566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_576 p) ec41470_3400_1g1_1173 → @Eq Real (ec41470_3400_1g1_576 p) (ec41470_3400_1g1_519 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1606 ec41470_3400_1g1_1173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2247 p r (ec41470_3400_1g1_519 p) (ec41470_3400_1g1_576 p) ec41470_3400_1g1_1606 ec41470_3400_1g1_1173 (ec41470_3400_1g1_3557 p r)

private theorem ec41470_3400_1g1_3590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3400_1g1_67 ec41470_3400_1g1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1262 ec41470_3400_1g1_1158) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2832 p r (ec41470_3400_1g1_3132 p r)

private theorem ec41470_3400_1g1_3591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1262 ec41470_3400_1g1_1158) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3590 p r ec41470_3400_1g1_189

private theorem ec41470_3400_1g1_3600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1583) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1583 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3591 p r)

private theorem ec41470_3400_1g1_3601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_161 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1241 ec41470_3400_1g1_1053) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2786 p r (ec41470_3400_1g1_3201 p r)

private theorem ec41470_3400_1g1_3602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1241 ec41470_3400_1g1_1053) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3601 p r (ec41470_3400_1g1_747 p)

private theorem ec41470_3400_1g1_3610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.mul (Nat.succ (nat_lit 13161841379246079999999)) ec41470_3400_1g1_1538) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2224 p r ec41470_3400_1g1_1538 Bool.false (nat_lit 13161841379246079999999) (ec41470_3400_1g1_3602 p r)

private theorem ec41470_3400_1g1_3611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1728 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1595 ec41470_3400_1g1_1728) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1595 ec41470_3400_1g1_1728 Bool.false Bool.false (ec41470_3400_1g1_3600 p r)

private theorem ec41470_3400_1g1_3612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_434 p) ec41470_3400_1g1_177) (Nat.add ec41470_3400_1g1_1284 ec41470_3400_1g1_974) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2707 p r (ec41470_3400_1g1_3381 p r)

private theorem ec41470_3400_1g1_3630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_3400_1g1_175 (ec41470_3400_1g1_432 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_975 ec41470_3400_1g1_1260) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3395 p r (ec41470_3400_1g1_2726 p r)

private theorem ec41470_3400_1g1_3631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_161 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1274 ec41470_3400_1g1_1058) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2796 p r (ec41470_3400_1g1_3331 p r)

private theorem ec41470_3400_1g1_3632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1274 ec41470_3400_1g1_1058) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3631 p r (ec41470_3400_1g1_747 p)

private theorem ec41470_3400_1g1_3634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3400_1g1_46 p r) (ec41470_3400_1g1_430 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1187 ec41470_3400_1g1_1176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3037 p r (ec41470_3400_1g1_3043 p r)

private theorem ec41470_3400_1g1_3635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 26323682758492159999999)) ec41470_3400_1g1_1556) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1556 Bool.false (nat_lit 26323682758492159999999) (ec41470_3400_1g1_3632 p r)

private theorem ec41470_3400_1g1_3636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_434 p) ec41470_3400_1g1_177) (Nat.add ec41470_3400_1g1_1310 ec41470_3400_1g1_995) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2699 p r (ec41470_3400_1g1_3455 p r)

private theorem ec41470_3400_1g1_3642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1964 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1564 ec41470_3400_1g1_1964) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1564 ec41470_3400_1g1_1964 Bool.false Bool.true (ec41470_3400_1g1_3635 p r)

private theorem ec41470_3400_1g1_3658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_3400_1g1_175 (ec41470_3400_1g1_432 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_994 ec41470_3400_1g1_1291) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3470 p r (ec41470_3400_1g1_2729 p r)

private theorem ec41470_3400_1g1_3679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_504 p))) (Nat.add ec41470_3400_1g1_1059 ec41470_3400_1g1_1126) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3204 p r (ec41470_3400_1g1_3068 p r)

private theorem ec41470_3400_1g1_3680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_975 ec41470_3400_1g1_1260) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3630 p r (ec41470_3400_1g1_2487 p)

private theorem ec41470_3400_1g1_3684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (ec41470_3400_1g1_743 p) ec41470_3400_1g1_1300 → @Eq Real (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_713 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1483 ec41470_3400_1g1_1300) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2229 p r (ec41470_3400_1g1_713 p) (ec41470_3400_1g1_743 p) ec41470_3400_1g1_1483 ec41470_3400_1g1_1300 (ec41470_3400_1g1_3679 p r)

private theorem ec41470_3400_1g1_3685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.mul (Nat.succ (nat_lit 13161841379245992345574)) ec41470_3400_1g1_1519) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2224 p r ec41470_3400_1g1_1519 Bool.true (nat_lit 13161841379245992345574) (ec41470_3400_1g1_3680 p r)

private theorem ec41470_3400_1g1_3690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_1743 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1530 ec41470_3400_1g1_1743) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2227 p r ec41470_3400_1g1_1530 ec41470_3400_1g1_1743 Bool.true Bool.true (ec41470_3400_1g1_3685 p r)

private theorem ec41470_3400_1g1_3692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1g1_129 ec41470_3400_1g1_57) (Nat.add ec41470_3400_1g1_1146 ec41470_3400_1g1_1030) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3079 p r (ec41470_3400_1g1_3271 p r)

private theorem ec41470_3400_1g1_3695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2222 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_46 p r) ec41470_3400_1g1_177) (Nat.add ec41470_3400_1g1_1167 ec41470_3400_1g1_974) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2988 p r (ec41470_3400_1g1_3381 p r)

private theorem ec41470_3400_1g1_3701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_994 ec41470_3400_1g1_1291) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3658 p r (ec41470_3400_1g1_2487 p)

private theorem ec41470_3400_1g1_3708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 26323682758492072345574)) ec41470_3400_1g1_1543) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1543 Bool.true (nat_lit 26323682758492072345574) (ec41470_3400_1g1_3701 p r)

private theorem ec41470_3400_1g1_3718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1568 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1551 ec41470_3400_1g1_1568) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1551 ec41470_3400_1g1_1568 Bool.true Bool.false (ec41470_3400_1g1_3708 p r)

private theorem ec41470_3400_1g1_3729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_504 p))) (Nat.add ec41470_3400_1g1_1078 ec41470_3400_1g1_1140) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3337 p r (ec41470_3400_1g1_3135 p r)

private theorem ec41470_3400_1g1_3740 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_743 p) ec41470_3400_1g1_1342 → @Eq Real (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_713 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1501 ec41470_3400_1g1_1342) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2247 p r (ec41470_3400_1g1_713 p) (ec41470_3400_1g1_743 p) ec41470_3400_1g1_1501 ec41470_3400_1g1_1342 (ec41470_3400_1g1_3729 p r)

private theorem ec41470_3400_1g1_3746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_304 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1177 ec41470_3400_1g1_1608) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2965 p r (ec41470_3400_1g1_3487 p r)

private theorem ec41470_3400_1g1_3747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1177 ec41470_3400_1g1_1608) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3746 p r (ec41470_3400_1g1_1753 p)

private theorem ec41470_3400_1g1_3748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1g1_129 ec41470_3400_1g1_57) (Nat.add ec41470_3400_1g1_1160 ec41470_3400_1g1_1040) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3160 p r (ec41470_3400_1g1_3368 p r)

private theorem ec41470_3400_1g1_3750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_430 p) ec41470_3400_1g1_177) (Nat.add ec41470_3400_1g1_1176 ec41470_3400_1g1_995) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3065 p r (ec41470_3400_1g1_3455 p r)

private theorem ec41470_3400_1g1_3753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1g1_1840) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2224 p r ec41470_3400_1g1_1840 Bool.false (nat_lit 22439526399) (ec41470_3400_1g1_3747 p r)

private theorem ec41470_3400_1g1_3755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_3400_1g1_114 ec41470_3400_1g1_443 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1044 ec41470_3400_1g1_1056) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3338 p r (ec41470_3400_1g1_3274 p r)

private theorem ec41470_3400_1g1_3756 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1044 ec41470_3400_1g1_1056) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3755 p r ec41470_3400_1g1_296

private theorem ec41470_3400_1g1_3758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_1888 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1845 ec41470_3400_1g1_1888) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2227 p r ec41470_3400_1g1_1845 ec41470_3400_1g1_1888 Bool.false Bool.false (ec41470_3400_1g1_3753 p r)

private theorem ec41470_3400_1g1_3760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.mul (Nat.succ (nat_lit 87654399)) ec41470_3400_1g1_1457) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2224 p r ec41470_3400_1g1_1457 Bool.false (nat_lit 87654399) (ec41470_3400_1g1_3756 p r)

private theorem ec41470_3400_1g1_3761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_304 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1197 ec41470_3400_1g1_1642) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3008 p r (ec41470_3400_1g1_3496 p r)

private theorem ec41470_3400_1g1_3762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1197 ec41470_3400_1g1_1642) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3761 p r (ec41470_3400_1g1_1753 p)

private theorem ec41470_3400_1g1_3763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_1547 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1464 ec41470_3400_1g1_1547) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2227 p r ec41470_3400_1g1_1464 ec41470_3400_1g1_1547 Bool.false Bool.false (ec41470_3400_1g1_3760 p r)

private theorem ec41470_3400_1g1_3764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1849) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1849 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3762 p r)

private theorem ec41470_3400_1g1_3767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1897 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1853 ec41470_3400_1g1_1897) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1853 ec41470_3400_1g1_1897 Bool.false Bool.false (ec41470_3400_1g1_3764 p r)

private theorem ec41470_3400_1g1_3784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1g1_71 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_46 p r) ec41470_3400_1g1_177) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1376 ec41470_3400_1g1_1475) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2552 p r (ec41470_3400_1g1_3695 p r)

private theorem ec41470_3400_1g1_3785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1376 ec41470_3400_1g1_1475) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3784 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_3400_1g1_46 p r)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_430 p) (ec41470_3400_1g1_46 p r) (ec41470_3400_1g1_330 p) (ec41470_3400_1g1_62 p r)))

private theorem ec41470_3400_1g1_3789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3400_1g1_60 ec41470_3400_1g1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_985 ec41470_3400_1g1_938) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3364 p r (ec41470_3400_1g1_3377 p r)

private theorem ec41470_3400_1g1_3790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_985 ec41470_3400_1g1_938) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3789 p r ec41470_3400_1g1_36

private theorem ec41470_3400_1g1_3794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.mul (Nat.succ (nat_lit 6399)) ec41470_3400_1g1_1821) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2224 p r ec41470_3400_1g1_1821 Bool.true (nat_lit 6399) (ec41470_3400_1g1_3785 p r)

private theorem ec41470_3400_1g1_3797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1g1_1423) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2224 p r ec41470_3400_1g1_1423 Bool.false (nat_lit 22439526399) (ec41470_3400_1g1_3790 p r)

private theorem ec41470_3400_1g1_3799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_576 p) (ec41470_3400_1g1_519 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1574 ec41470_3400_1g1_1159) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3556 p r (ec41470_3400_1g1_2991 p r)

private theorem ec41470_3400_1g1_3800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_3400_1g1_114 ec41470_3400_1g1_443 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1051 ec41470_3400_1g1_1066) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3402 p r (ec41470_3400_1g1_3371 p r)

private theorem ec41470_3400_1g1_3801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1051 ec41470_3400_1g1_1066) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3800 p r ec41470_3400_1g1_296

private theorem ec41470_3400_1g1_3805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_1994 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1828 ec41470_3400_1g1_1994) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2227 p r ec41470_3400_1g1_1828 ec41470_3400_1g1_1994 Bool.true Bool.false (ec41470_3400_1g1_3794 p r)

private theorem ec41470_3400_1g1_3807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 175308799)) ec41470_3400_1g1_1465) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1465 Bool.false (nat_lit 175308799) (ec41470_3400_1g1_3801 p r)

private theorem ec41470_3400_1g1_3808 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1574 ec41470_3400_1g1_1159) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3799 p r (ec41470_3400_1g1_2265 p)

private theorem ec41470_3400_1g1_3813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1g1_1825) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2224 p r ec41470_3400_1g1_1825 Bool.false (nat_lit 22439526399) (ec41470_3400_1g1_3808 p r)

private theorem ec41470_3400_1g1_3817 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_713 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1483 ec41470_3400_1g1_1300) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3684 p r (ec41470_3400_1g1_2648 p r)

private theorem ec41470_3400_1g1_3821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1483 ec41470_3400_1g1_1300) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3817 p r (ec41470_3400_1g1_2111 p)

private theorem ec41470_3400_1g1_3826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_576 p) (ec41470_3400_1g1_519 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1606 ec41470_3400_1g1_1173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3566 p r (ec41470_3400_1g1_3077 p r)

private theorem ec41470_3400_1g1_3827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1g1_1804) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2224 p r ec41470_3400_1g1_1804 Bool.false (nat_lit 22439526399) (ec41470_3400_1g1_3821 p r)

private theorem ec41470_3400_1g1_3830 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1606 ec41470_3400_1g1_1173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3826 p r (ec41470_3400_1g1_2265 p)

private theorem ec41470_3400_1g1_3831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_1883 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1806 ec41470_3400_1g1_1883) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2227 p r ec41470_3400_1g1_1806 ec41470_3400_1g1_1883 Bool.false Bool.false (ec41470_3400_1g1_3827 p r)

private theorem ec41470_3400_1g1_3833 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1g1_460 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_430 p) ec41470_3400_1g1_177) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1396 ec41470_3400_1g1_1485) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2565 p r (ec41470_3400_1g1_3750 p r)

private theorem ec41470_3400_1g1_3834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1396 ec41470_3400_1g1_1485) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3833 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_3400_1g1_430 p)).2.1 (ec41470_3400_1g1_330 p))

private theorem ec41470_3400_1g1_3835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3400_1g1_60 ec41470_3400_1g1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1011 ec41470_3400_1g1_954) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3442 p r (ec41470_3400_1g1_3453 p r)

private theorem ec41470_3400_1g1_3836 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1011 ec41470_3400_1g1_954) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3835 p r ec41470_3400_1g1_36

private theorem ec41470_3400_1g1_3838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1837) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1837 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3830 p r)

private theorem ec41470_3400_1g1_3839 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 12799)) ec41470_3400_1g1_1830) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1830 Bool.true (nat_lit 12799) (ec41470_3400_1g1_3834 p r)

private theorem ec41470_3400_1g1_3840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1431) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1431 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3836 p r)

private theorem ec41470_3400_1g1_3843 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1915 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1436 ec41470_3400_1g1_1915) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1436 ec41470_3400_1g1_1915 Bool.false Bool.false (ec41470_3400_1g1_3840 p r)

private theorem ec41470_3400_1g1_3847 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_713 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1501 ec41470_3400_1g1_1342) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3740 p r (ec41470_3400_1g1_2638 p r)

private theorem ec41470_3400_1g1_3848 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1501 ec41470_3400_1g1_1342) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3847 p r (ec41470_3400_1g1_2111 p)

private theorem ec41470_3400_1g1_3850 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1595 ec41470_3400_1g1_1728) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3611 p r (ec41470_3400_1g1_3036 p r)

private theorem ec41470_3400_1g1_3856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1819) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1819 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3848 p r)

private theorem ec41470_3400_1g1_3860 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1973 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1937 ec41470_3400_1g1_1973) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1937 ec41470_3400_1g1_1973 Bool.false Bool.false (ec41470_3400_1g1_3850 p r)

private theorem ec41470_3400_1g1_3862 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1887 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1826 ec41470_3400_1g1_1887) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1826 ec41470_3400_1g1_1887 Bool.false Bool.false (ec41470_3400_1g1_3856 p r)

private theorem ec41470_3400_1g1_3891 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_3400_1g1_482 p) (ec41470_3400_1g1_555 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1034 ec41470_3400_1g1_1532) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3355 p r (ec41470_3400_1g1_3612 p r)

private theorem ec41470_3400_1g1_3892 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1034 ec41470_3400_1g1_1532) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3891 p r (ec41470_3400_1g1_614 p)

private theorem ec41470_3400_1g1_3895 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.mul (Nat.succ (nat_lit 20083376127999)) ec41470_3400_1g1_1761) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2224 p r ec41470_3400_1g1_1761 Bool.true (nat_lit 20083376127999) (ec41470_3400_1g1_3892 p r)

private theorem ec41470_3400_1g1_3915 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_3400_1g1_482 p) (ec41470_3400_1g1_555 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1039 ec41470_3400_1g1_1552) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3425 p r (ec41470_3400_1g1_3636 p r)

private theorem ec41470_3400_1g1_3916 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1039 ec41470_3400_1g1_1552) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3915 p r (ec41470_3400_1g1_614 p)

private theorem ec41470_3400_1g1_3919 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 40166752255999)) ec41470_3400_1g1_1776) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1776 Bool.true (nat_lit 40166752255999) (ec41470_3400_1g1_3916 p r)

private theorem ec41470_3400_1g1_3921 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2001 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1789 ec41470_3400_1g1_2001) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1789 ec41470_3400_1g1_2001 Bool.true Bool.false (ec41470_3400_1g1_3919 p r)

private theorem ec41470_3400_1g1_3924 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3400_1g1_56 ec41470_3400_1g1_286 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_999 ec41470_3400_1g1_1476) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3354 p r (ec41470_3400_1g1_3692 p r)

private theorem ec41470_3400_1g1_3925 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_999 ec41470_3400_1g1_1476) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3924 p r ec41470_3400_1g1_292

private theorem ec41470_3400_1g1_3926 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1g1_1718) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2224 p r ec41470_3400_1g1_1718 Bool.false (nat_lit 22439526399) (ec41470_3400_1g1_3925 p r)

private theorem ec41470_3400_1g1_3927 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_1878 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1725 ec41470_3400_1g1_1878) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2227 p r ec41470_3400_1g1_1725 ec41470_3400_1g1_1878 Bool.false Bool.false (ec41470_3400_1g1_3926 p r)

private theorem ec41470_3400_1g1_3934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1705 ec41470_3400_1g1_1429) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3078 p r (ec41470_3400_1g1_3797 p r)

private theorem ec41470_3400_1g1_3936 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_1981 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1904 ec41470_3400_1g1_1981) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2227 p r ec41470_3400_1g1_1904 ec41470_3400_1g1_1981 Bool.false Bool.false (ec41470_3400_1g1_3934 p r)

private theorem ec41470_3400_1g1_3937 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3400_1g1_56 ec41470_3400_1g1_286 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1015 ec41470_3400_1g1_1491) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3424 p r (ec41470_3400_1g1_3748 p r)

private theorem ec41470_3400_1g1_3938 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1015 ec41470_3400_1g1_1491) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3937 p r ec41470_3400_1g1_292

private theorem ec41470_3400_1g1_3939 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1732) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1732 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3938 p r)

private theorem ec41470_3400_1g1_3942 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1471 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1740 ec41470_3400_1g1_1471) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1740 ec41470_3400_1g1_1471 Bool.false Bool.false (ec41470_3400_1g1_3939 p r)

private theorem ec41470_3400_1g1_3945 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1845 ec41470_3400_1g1_1888) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3758 p r (ec41470_3400_1g1_3466 p r)

private theorem ec41470_3400_1g1_3946 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1853 ec41470_3400_1g1_1897) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3767 p r (ec41470_3400_1g1_3439 p r)

private theorem ec41470_3400_1g1_3947 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_2060 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_2003 ec41470_3400_1g1_2060) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2227 p r ec41470_3400_1g1_2003 ec41470_3400_1g1_2060 Bool.false Bool.false (ec41470_3400_1g1_3945 p r)

private theorem ec41470_3400_1g1_3948 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2067 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2010 ec41470_3400_1g1_2067) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_2010 ec41470_3400_1g1_2067 Bool.false Bool.false (ec41470_3400_1g1_3946 p r)

private theorem ec41470_3400_1g1_3952 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1707 ec41470_3400_1g1_1833) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3291 p r (ec41470_3400_1g1_3839 p r)

private theorem ec41470_3400_1g1_3955 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1806 ec41470_3400_1g1_1883) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3831 p r (ec41470_3400_1g1_3472 p r)

private theorem ec41470_3400_1g1_3956 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1865 ec41470_3400_1g1_1827) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3507 p r (ec41470_3400_1g1_3813 p r)

private theorem ec41470_3400_1g1_3959 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1464 ec41470_3400_1g1_1547) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3763 p r (ec41470_3400_1g1_3610 p r)

private theorem ec41470_3400_1g1_3960 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1674 ec41470_3400_1g1_1765) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3294 p r (ec41470_3400_1g1_3895 p r)

private theorem ec41470_3400_1g1_3961 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1877 ec41470_3400_1g1_1842) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3539 p r (ec41470_3400_1g1_3838 p r)

private theorem ec41470_3400_1g1_3962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_2051 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1948 ec41470_3400_1g1_2051) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2227 p r ec41470_3400_1g1_1948 ec41470_3400_1g1_2051 Bool.true Bool.true (ec41470_3400_1g1_3960 p r)

private theorem ec41470_3400_1g1_3965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1826 ec41470_3400_1g1_1887) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3862 p r (ec41470_3400_1g1_3506 p r)

private theorem ec41470_3400_1g1_3986 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1869 ec41470_3400_1g1_1992) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3531 p r (ec41470_3400_1g1_3956 p r)

private theorem ec41470_3400_1g1_3991 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1564 ec41470_3400_1g1_1964) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3642 p r (ec41470_3400_1g1_3952 p r)

private theorem ec41470_3400_1g1_3992 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2049 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2016 ec41470_3400_1g1_2049) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_2016 ec41470_3400_1g1_2049 Bool.true Bool.true (ec41470_3400_1g1_3991 p r)

private theorem ec41470_3400_1g1_3994 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1884 ec41470_3400_1g1_2000) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3555 p r (ec41470_3400_1g1_3961 p r)

private theorem ec41470_3400_1g1_4004 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1740 ec41470_3400_1g1_1471) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3942 p r (ec41470_3400_1g1_3807 p r)

private theorem ec41470_3400_1g1_4006 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1828 ec41470_3400_1g1_1994) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3805 p r (ec41470_3400_1g1_3955 p r)

private theorem ec41470_3400_1g1_4012 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1789 ec41470_3400_1g1_2001) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3921 p r (ec41470_3400_1g1_3965 p r)

private theorem ec41470_3400_1g1_4013 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1725 ec41470_3400_1g1_1878) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3927 p r (ec41470_3400_1g1_3959 p r)

private theorem ec41470_3400_1g1_4025 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1436 ec41470_3400_1g1_1915) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3843 p r (ec41470_3400_1g1_4004 p r)

private theorem ec41470_3400_1g1_4031 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_2003 ec41470_3400_1g1_2060) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3947 p r (ec41470_3400_1g1_3986 p r)

private theorem ec41470_3400_1g1_4032 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_2119 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_2129 ec41470_3400_1g1_2119) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2227 p r ec41470_3400_1g1_2129 ec41470_3400_1g1_2119 Bool.false Bool.true (ec41470_3400_1g1_4031 p r)

private theorem ec41470_3400_1g1_4038 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2010 ec41470_3400_1g1_2067) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3948 p r (ec41470_3400_1g1_3994 p r)

private theorem ec41470_3400_1g1_4039 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2118 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2133 ec41470_3400_1g1_2118) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_2133 ec41470_3400_1g1_2118 Bool.false Bool.true (ec41470_3400_1g1_4038 p r)

private theorem ec41470_3400_1g1_4045 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1948 ec41470_3400_1g1_2051) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3962 p r (ec41470_3400_1g1_4006 p r)

private theorem ec41470_3400_1g1_4046 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_1904 ec41470_3400_1g1_1981) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3936 p r (ec41470_3400_1g1_4013 p r)

private theorem ec41470_3400_1g1_4047 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_2116 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_2059 ec41470_3400_1g1_2116) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2227 p r ec41470_3400_1g1_2059 ec41470_3400_1g1_2116 Bool.false Bool.true (ec41470_3400_1g1_4046 p r)

private theorem ec41470_3400_1g1_4048 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1937 ec41470_3400_1g1_1973) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3860 p r (ec41470_3400_1g1_4025 p r)

private theorem ec41470_3400_1g1_4049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2131 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2068 ec41470_3400_1g1_2131) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_2068 ec41470_3400_1g1_2131 Bool.false Bool.true (ec41470_3400_1g1_4048 p r)

private theorem ec41470_3400_1g1_4054 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2016 ec41470_3400_1g1_2049) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3992 p r (ec41470_3400_1g1_4012 p r)

private theorem ec41470_3400_1g1_4065 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_2059 ec41470_3400_1g1_2116) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_4047 p r (ec41470_3400_1g1_4045 p r)

private theorem ec41470_3400_1g1_4066 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) ec41470_3400_1g1_2268 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.add ec41470_3400_1g1_2217 ec41470_3400_1g1_2268) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2316 p r (ec41470_3400_1g1_4065 p r)

private theorem ec41470_3400_1g1_4069 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2068 ec41470_3400_1g1_2131) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_4049 p r (ec41470_3400_1g1_4054 p r)

private theorem ec41470_3400_1g1_4070 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2272 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2256 ec41470_3400_1g1_2272) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2330 p r (ec41470_3400_1g1_4069 p r)

private theorem ec41470_3400_1g1_4082 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2224 p r

private theorem ec41470_3400_1g1_4084 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r

private theorem ec41470_3400_1g1_4086 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (ec41470_3400_1g1_22 (ec41470_3400_1g1_486 p r) (ec41470_3400_1g1_1168 p)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_1175 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_4085 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (ec41470_3400_1g1_22 (ec41470_3400_1g1_486 p r) (ec41470_3400_1g1_1168 p))) ↦ ec41470_3400_1g1_1185 p (ec41470_3400_1g1_4085 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec41470_3400_1g1_4085 p r) (ec41470_3400_1g1_1168 p) h) (ec41470_3400_1g1_2368 p)

private theorem ec41470_3400_1g1_4087 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_4084 p r

private theorem ec41470_3400_1g1_4088 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2222 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_4082 p r

private theorem ec41470_3400_1g1_4090 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (ec41470_3400_1g1_22 (ec41470_3400_1g1_486 p r) (ec41470_3400_1g1_1168 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (ec41470_3400_1g1_22 (ec41470_3400_1g1_486 p r) (ec41470_3400_1g1_1168 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard_q842 (ec41470_3400_1g1_4083 p r) (ec41470_3400_1g1_430 p) (fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_3400_1g1_4083 p r) (ec41470_3400_1g1_430 p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 90874012) ec41470_3400_1g1_451 (ec41470_3400_1g1_1741 p) (Nat.add ec41470_3400_1g1_1841 ec41470_3400_1g1_1932) (ec41470_3400_1g1_2579 p (ec41470_3400_1g1_2470 p (ec41470_3400_1g1_1781 p ec41470_3400_1g1_912 ec41470_3400_1g1_1478 Bool.false Bool.false (ec41470_3400_1g1_1784 p ec41470_3400_1g1_895 Bool.false (nat_lit 275199) (ec41470_3400_1g1_1786 p ec41470_3400_1g1_611 (ec41470_3400_1g1_149 p) ec41470_3400_1g1_656 ec41470_3400_1g1_620 (ec41470_3400_1g1_1772 p ec41470_3400_1g1_401 ec41470_3400_1g1_611 (ec41470_3400_1g1_1533 p) (ec41470_3400_1g1_2023 p)) (ec41470_3400_1g1_2167 p) (ec41470_3400_1g1_2091 p))) (ec41470_3400_1g1_2387 p (ec41470_3400_1g1_1784 p ec41470_3400_1g1_1072 Bool.false (nat_lit 3199) (ec41470_3400_1g1_2350 p (ec41470_3400_1g1_511 p (ec41470_3400_1g1_687 p) (ec41470_3400_1g1_2097 p) (ec41470_3400_1g1_3550 p r (ec41470_3400_1g1_4074_q842 p r (ec41470_3400_1g1_4070 p r (ec41470_3400_1g1_4039 p r (ec41470_3400_1g1_4035_q842 p r (ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1787 ec41470_3400_1g1_1905 Bool.true Bool.true (ec41470_3400_1g1_4087 p r ec41470_3400_1g1_1770 Bool.true (nat_lit 44879052799) (ec41470_3400_1g1_2543 p r (ec41470_3400_1g1_4086 p r h))) (ec41470_3400_1g1_3718 p r (ec41470_3400_1g1_4087 p r ec41470_3400_1g1_1560 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3634 p r h_1)))))))))))))))) ((by decide +kernel))) fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec41470_3400_1g1_430 p) (ec41470_3400_1g1_4083 p r)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 90886812) ec41470_3400_1g1_478 (ec41470_3400_1g1_1792 p r) (Nat.add ec41470_3400_1g1_1859 ec41470_3400_1g1_1959) (ec41470_3400_1g1_2605 p r (ec41470_3400_1g1_2488 p r (ec41470_3400_1g1_2442 p r (ec41470_3400_1g1_2409 p r (ec41470_3400_1g1_1824 p r ec41470_3400_1g1_1133 Bool.false (nat_lit 3199) (ec41470_3400_1g1_2378 p r (ec41470_3400_1g1_511 p (ec41470_3400_1g1_4089 p r) (ec41470_3400_1g1_2097 p) (ec41470_3400_1g1_3546 p r (ec41470_3400_1g1_4072_q842 p r (ec41470_3400_1g1_4066 p r (ec41470_3400_1g1_4032 p r (ec41470_3400_1g1_4026_q842 p r (ec41470_3400_1g1_2227 p r ec41470_3400_1g1_1764 ec41470_3400_1g1_1927 Bool.true Bool.true (ec41470_3400_1g1_4088 p r ec41470_3400_1g1_1760 Bool.true (nat_lit 22439526399) (ec41470_3400_1g1_2534 p r (ec41470_3400_1g1_4086 p r h))) (ec41470_3400_1g1_3690 p r (ec41470_3400_1g1_4088 p r ec41470_3400_1g1_1735 Bool.true (nat_lit 419430399) (ec41470_3400_1g1_2746 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt_q842 Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 0) (ec41470_3400_1g1_430 p) (ec41470_3400_1g1_4089 p r) (ec41470_3400_1g1_2096 p) h_1))))))))))))))))) ((by decide +kernel))

private theorem ec41470_3400_1g1_4091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), ec41470_3400_1g1_22 (ec41470_3400_1g1_486 p r) (ec41470_3400_1g1_1168 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @Classical.byContradiction (ec41470_3400_1g1_22 (ec41470_3400_1g1_486 p r) (ec41470_3400_1g1_1168 p)) (ec41470_3400_1g1_4090 p r)

private theorem ec41470_3400_1g1_4092_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), ec41470_3400_1g1_22 (ec41470_3400_1g1_541 p) (ec41470_3400_1g1_1168 p) → And (ec41470_3400_1g1_22 (ec41470_3400_1g1_486 p r) (ec41470_3400_1g1_1168 p)) (ec41470_3400_1g1_22 (ec41470_3400_1g1_541 p) (ec41470_3400_1g1_1168 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @And.intro (ec41470_3400_1g1_22 (ec41470_3400_1g1_486 p r) (ec41470_3400_1g1_1168 p)) (ec41470_3400_1g1_22 (ec41470_3400_1g1_541 p) (ec41470_3400_1g1_1168 p)) (ec41470_3400_1g1_4091 p r)

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4092_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4092_q842_oai
