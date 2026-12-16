-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1_1652_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:44:52.628337+00:00
-- url     : https://prove2.me/submissions/a34f4cd5-744b-44d6-9dc7-84af5f9e8acd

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
import Definitions.hex_cd.hex_73.Def_OAIQ842AE016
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
import Theorems.hex_5c.hex_ee.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_q842
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_85.hex_e0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_20.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_pow_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_77.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842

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

private theorem ec41470_4531_1_53 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4531_1_33 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4531_1_33 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4531_1_33 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4531_1_33 p) → @LE.le Real Real.instLE (ec41470_4531_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_4531_1_33 p)

private theorem ec41470_4531_1_65 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 512) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 512) (nat_lit 9) (nat_lit 2) ((by decide +kernel))

private theorem ec41470_4531_1_99 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4531_1_33 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) ec41470_4531_1_28)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) ec41470_4531_1_28)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_4531_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4531_1_33 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4531_1_33 p) → @LE.le Real Real.instLE (ec41470_4531_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) ec41470_4531_1_28) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_4531_1_53 p ec41470_4531_1_28 ((by decide +kernel))).2

private theorem ec41470_4531_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_4531_1_105 ec41470_4531_1_30) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_4531_1_30) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_4531_1_30) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_4531_1_105 ec41470_4531_1_30 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_4531_1_231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_4531_1_108 (ec41470_4531_1_120 p)) (ec41470_4531_1_120 p) Bool.false (nat_lit 512) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_4531_1_108 (ec41470_4531_1_120 p) Bool.false (nat_lit 512) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 512))

private theorem ec41470_4531_1_274 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_35 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259

private theorem ec41470_4531_1_276 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259 ec41470_4531_1_35 ec41470_4531_1_259 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259

private theorem ec41470_4531_1_279 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_35 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259

private theorem ec41470_4531_1_430 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259 ec41470_4531_1_2 ec41470_4531_1_77 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259 ec41470_4531_1_2 ec41470_4531_1_186 ec41470_4531_1_77 ec41470_4531_1_276

private theorem ec41470_4531_1_543 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4531_1_186 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259 (Nat.add ec41470_4531_1_88 ec41470_4531_1_106) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4531_1_186 (nat_lit 0) (ec41470_4531_1_51 ec41470_4531_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_4531_1_275) (ec41470_4531_1_274 ec41470_4531_1_2 ec41470_4531_1_186 ec41470_4531_1_77 ec41470_4531_1_276) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_4531_1_275 ec41470_4531_1_88 ec41470_4531_1_106 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_4531_1_275 ec41470_4531_1_75 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_4531_1_275 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4531_1_48 (nat_lit 0) ec41470_4531_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_4531_1_275) (ec41470_4531_1_279 (nat_lit 1) ec41470_4531_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_4531_1_430) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_4531_1_275 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_4531_1_48) ec41470_4531_1_186 ec41470_4531_1_68 ec41470_4531_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_4531_1_275 ec41470_4531_1_48 ec41470_4531_1_59 (nat_lit 10000000000) (ec41470_4531_1_274 (nat_lit 1) ec41470_4531_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_4531_1_430)) (ec41470_4531_1_279 ec41470_4531_1_2 ec41470_4531_1_186 ec41470_4531_1_77 ec41470_4531_1_276) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_4531_1_186 ec41470_4531_1_48 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_4531_1_154)))

private theorem ec41470_4531_1_545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_4531_1_33 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4531_1_186 (ec41470_4531_1_33 p) ec41470_4531_1_543 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_4531_1_547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) ec41470_4531_1_28) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_4531_1_99 p).1 (ec41470_4531_1_545 p)

private theorem ec41470_4531_1_548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4531_1_238 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4531_1_120 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 512) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_4531_1_238 p) (ec41470_4531_1_120 p) Bool.false (nat_lit 512) (nat_lit 1) (ec41470_4531_1_231 p) ((by decide +kernel))).1 (ec41470_4531_1_547 p)

private theorem ec41470_7091_1_4 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@Eq Real (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 512) (@instOfNatAtLeastTwo Real (nat_lit 512) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 511) (instOfNatNat (nat_lit 511))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 196) (instOfNatNat (nat_lit 196)))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Plan.bounds p r

private theorem ec41470_7091_1_6 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec41470_7091_1_32 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec41470_7091_1_33 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_6 p).1

private theorem ec41470_7091_1_34 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_7091_1_4 p r).2

private theorem ec41470_7091_1_35 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_6 p).2

private theorem ec41470_7091_1_36 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_35 p).1

private theorem ec41470_7091_1_40 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_7091_1_34 p r).1

private theorem ec41470_7091_1_47 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_35 p).2

private theorem ec41470_7091_1_50 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_47 p).2.2

private theorem ec41470_7091_1_66 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec41470_7091_1_73 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_7091_1_2 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_2 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_2 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7091_1_2 p))) (And (@LT.lt Real Real.instLT (ec41470_7091_1_2 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_7091_1_2 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_2 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7091_1_2 p))) (@LE.le Real Real.instLE (ec41470_7091_1_2 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_7091_1_2 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_7091_1_2 p)

private theorem ec41470_7091_1_79 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_50 p).2

private theorem ec41470_7091_1_80 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_50 p).1

private theorem ec41470_7091_1_89 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_79 p).1

private theorem ec41470_7091_1_93 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) n)) (@LT.lt Real Real.instLT (ec41470_7091_1_71 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) n)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_7091_1_71 p)

private theorem ec41470_7091_1_95 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) y) :=
  ec41470_7091_1_66 (nat_lit 8)

private theorem ec41470_7091_1_103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_67 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_67 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_67 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_67 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_67 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_67 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_67 p) → @LE.le Real Real.instLE (ec41470_7091_1_67 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_67 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_7091_1_67 p)

private theorem ec41470_7091_1_105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_71 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_71 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_71 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_71 p) → @LE.le Real Real.instLE (ec41470_7091_1_71 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_7091_1_71 p)

private theorem ec41470_7091_1_116 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec41470_7091_1_86 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_7091_1_86 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_7091_1_86

private theorem ec41470_7091_1_125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_7091_1_49)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) ec41470_7091_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842 (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_7091_1_49

private theorem ec41470_7091_1_131 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

private theorem ec41470_7091_1_158 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_51 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_51 p) → @LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1_51 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1_51 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_51 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_51 p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1_51 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1_51 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_51 p) → @LE.le Real Real.instLE (ec41470_7091_1_51 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_51 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_51 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p)

private theorem ec41470_7091_1_164 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_7091_1_119) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1_119 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_7091_1_119 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_119 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec41470_7091_1_119

private theorem ec41470_7091_1_173 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_7091_1_119) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1_119 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1_119 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec41470_7091_1_119

private theorem ec41470_7091_1_174 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_7091_1_119) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1_119 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_7091_1_119 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_119 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec41470_7091_1_119

private theorem ec41470_7091_1_175 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_7091_1_119) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_7091_1_119 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_7091_1_119 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec41470_7091_1_119 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_7091_1_119 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec41470_7091_1_119

private theorem ec41470_7091_1_176 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_7091_1_119), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1_119 s ec41470_7091_1_119 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec41470_7091_1_119

private theorem ec41470_7091_1_185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_78 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_8 p r) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_78 p) (ec41470_7091_1_8 p r))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_78 p) → @LT.lt Real Real.instLT (ec41470_7091_1_8 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_78 p) (ec41470_7091_1_8 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_8 p r) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_78 p) (ec41470_7091_1_8 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_7091_1_8 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_78 p) (ec41470_7091_1_8 p r))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_78 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_8 p r) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_78 p) (ec41470_7091_1_8 p r))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_78 p) → @LE.le Real Real.instLE (ec41470_7091_1_8 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_78 p) (ec41470_7091_1_8 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_8 p r) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_78 p) (ec41470_7091_1_8 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_7091_1_8 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_78 p) (ec41470_7091_1_8 p r))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_78 p) → @LE.le Real Real.instLE (ec41470_7091_1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_78 p) (ec41470_7091_1_8 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_8 p r) → @LE.le Real Real.instLE (ec41470_7091_1_8 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_78 p) (ec41470_7091_1_8 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_78 p) (ec41470_7091_1_8 p r)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_78 p) (ec41470_7091_1_8 p r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_78 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_8 p r)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_78 p) (ec41470_7091_1_8 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_78 p) (ec41470_7091_1_8 p r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_78 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_8 p r)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_7091_1_78 p) (ec41470_7091_1_8 p r)

private theorem ec41470_7091_1_222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_51 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_51 p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1_51 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1_51 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_51 p) → @LE.le Real Real.instLE (ec41470_7091_1_51 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_51 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_51 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_158 p).2.2.2.2

private theorem ec41470_7091_1_228 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_7091_1_231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_7091_1_62)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_7091_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7091_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_7091_1_62) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_7091_1_62 ((by decide +kernel))).2

private theorem ec41470_7091_1_232 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec41470_7091_1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_71 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) ec41470_7091_1_61)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) ec41470_7091_1_61)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7091_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_71 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_71 p) → @LE.le Real Real.instLE (ec41470_7091_1_71 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) ec41470_7091_1_61) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_105 p ec41470_7091_1_61 ((by decide +kernel))).2

private theorem ec41470_7091_1_281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_71 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) ec41470_7091_1_60)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) ec41470_7091_1_60)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7091_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_71 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_71 p) → @LE.le Real Real.instLE (ec41470_7091_1_71 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) ec41470_7091_1_60) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_105 p ec41470_7091_1_60 ((by decide +kernel))).2

private theorem ec41470_7091_1_282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_71 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) ec41470_7091_1_54)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) ec41470_7091_1_54)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7091_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_71 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_71 p) → @LE.le Real Real.instLE (ec41470_7091_1_71 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) ec41470_7091_1_54) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_105 p ec41470_7091_1_54 ((by decide +kernel))).2

private theorem ec41470_7091_1_283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_71 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) ec41470_7091_1_63)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) ec41470_7091_1_63)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7091_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_71 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_71 p) → @LE.le Real Real.instLE (ec41470_7091_1_71 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) ec41470_7091_1_63) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_105 p ec41470_7091_1_63 ((by decide +kernel))).2

private theorem ec41470_7091_1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) ec41470_7091_1_60)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7091_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_71 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_281 p).2.1

private theorem ec41470_7091_1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) ec41470_7091_1_54)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7091_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_71 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_282 p).2.1

private theorem ec41470_7091_1_288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) ec41470_7091_1_63)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7091_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_71 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_283 p).2.1

private theorem ec41470_7091_1_335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_7091_1_325 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_7091_1_325 p))) (ec41470_7091_1_325 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_7091_1_325 p)

private theorem ec41470_7091_1_338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_7091_1_328 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_328 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_7091_1_328 p)

private theorem ec41470_7091_1_340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_7091_1_326 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_7091_1_326 p))) (ec41470_7091_1_326 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_7091_1_326 p)

private theorem ec41470_7091_1_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_7091_1_325 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_335 p).1

private theorem ec41470_7091_1_348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_7091_1_326 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_340 p).1

private theorem ec41470_7091_1_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_7091_1_331 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_331 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_331 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7091_1_331 p))) (And (@LT.lt Real Real.instLT (ec41470_7091_1_331 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_7091_1_331 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_331 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7091_1_331 p))) (@LE.le Real Real.instLE (ec41470_7091_1_331 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_7091_1_331 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_7091_1_331 p)

private theorem ec41470_7091_1_376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec41470_7091_1_314 p) (OAI.NumberTheory.ABC.Effective.Params.H p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec41470_7091_1_314 p) (ec41470_7091_1_36 p)

private theorem ec41470_7091_1_405 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_7091_1_308 ec41470_7091_1_65) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_7091_1_65) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_7091_1_65) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_7091_1_308 ec41470_7091_1_65 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_7091_1_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (ec41470_7091_1_28 p)) (@Nat.cast Real Real.instNatCast (ec41470_7091_1_312 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq_q842 (ec41470_7091_1_28 p) (ec41470_7091_1_312 p) (ec41470_7091_1_79 p).2.1

private theorem ec41470_7091_1_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_7091_1_315 (ec41470_7091_1_100 p)) (ec41470_7091_1_100 p) Bool.false (nat_lit 8) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_7091_1_315 (ec41470_7091_1_100 p) Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 8))

private theorem ec41470_7091_1_433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_7091_1_419 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_419 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_419 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7091_1_419 p))) (And (@LT.lt Real Real.instLT (ec41470_7091_1_419 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_7091_1_419 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_419 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7091_1_419 p))) (@LE.le Real Real.instLE (ec41470_7091_1_419 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_7091_1_419 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_7091_1_419 p)

private theorem ec41470_7091_1_436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_301 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_264 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_301 p) → @LT.lt Real Real.instLT (ec41470_7091_1_264 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1_301 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_264 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1_301 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_7091_1_264 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_301 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_264 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_301 p) → @LE.le Real Real.instLE (ec41470_7091_1_264 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1_301 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_264 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1_301 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_7091_1_264 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_301 p) → @LE.le Real Real.instLE (ec41470_7091_1_301 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_264 p) → @LE.le Real Real.instLE (ec41470_7091_1_264 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_301 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_264 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_301 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_264 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_7091_1_301 p) (ec41470_7091_1_264 p)

private theorem ec41470_7091_1_438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_419 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7091_1_419 p))) (And (@LT.lt Real Real.instLT (ec41470_7091_1_419 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_7091_1_419 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_419 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7091_1_419 p))) (@LE.le Real Real.instLE (ec41470_7091_1_419 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_7091_1_419 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_433 p).2

private theorem ec41470_7091_1_453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_301 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_264 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_301 p) → @LE.le Real Real.instLE (ec41470_7091_1_264 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1_301 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_264 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1_301 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_7091_1_264 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_301 p) → @LE.le Real Real.instLE (ec41470_7091_1_301 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_264 p) → @LE.le Real Real.instLE (ec41470_7091_1_264 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_301 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_264 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_301 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_264 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_436 p).2.2.2.2

private theorem ec41470_7091_1_475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_7091_1_471 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_471 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_7091_1_471 p)

private theorem ec41470_7091_1_481 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_7091_1_114 ec41470_7091_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_7091_1_114 ec41470_7091_1_410) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_114 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec41470_7091_1_114 ec41470_7091_1_410

private theorem ec41470_7091_1_483 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_7091_1_114 ec41470_7091_1_410 ec41470_7091_1_114 ec41470_7091_1_410 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec41470_7091_1_114 ec41470_7091_1_410

private theorem ec41470_7091_1_484 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_7091_1_114 ec41470_7091_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_7091_1_114 ec41470_7091_1_410 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec41470_7091_1_114 ec41470_7091_1_410

private theorem ec41470_7091_1_486 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_7091_1_114 ec41470_7091_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_7091_1_114 ec41470_7091_1_410) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_114 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec41470_7091_1_114 ec41470_7091_1_410

private theorem ec41470_7091_1_492 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_482 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_482 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_7091_1_482

private theorem ec41470_7091_1_493 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1_482 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1_482 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_7091_1_482

private theorem ec41470_7091_1_496 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_482 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_482 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_7091_1_482

private theorem ec41470_7091_1_505 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_7091_1_69 ec41470_7091_1_469 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec41470_7091_1_69 ec41470_7091_1_469) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec41470_7091_1_69 ec41470_7091_1_469

private theorem ec41470_7091_1_507 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_7091_1_69 ec41470_7091_1_469 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec41470_7091_1_69 ec41470_7091_1_469) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec41470_7091_1_69 ec41470_7091_1_469

private theorem ec41470_7091_1_509 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_7091_1_69 ec41470_7091_1_469 ec41470_7091_1_69 ec41470_7091_1_469 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec41470_7091_1_69 ec41470_7091_1_469

private theorem ec41470_7091_1_518 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_504 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_504 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_7091_1_504

private theorem ec41470_7091_1_519 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_504 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_504 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_7091_1_504

private theorem ec41470_7091_1_520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec41470_7091_1_305 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec41470_7091_1_99 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_7091_1_305 p) (ec41470_7091_1_99 p) Bool.false (nat_lit 1) (nat_lit 0) (ec41470_7091_1_116 (ec41470_7091_1_99 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

private theorem ec41470_7091_1_522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_7091_1_303 (ec41470_7091_1_330 p)) (ec41470_7091_1_330 p) Bool.false (nat_lit 512) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_7091_1_303 (ec41470_7091_1_330 p) Bool.false (nat_lit 512) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 512))

private theorem ec41470_7091_1_537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_328 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_371 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_328 p) (ec41470_7091_1_371 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_328 p) → @LT.lt Real Real.instLT (ec41470_7091_1_371 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_328 p) (ec41470_7091_1_371 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1_328 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_371 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_328 p) (ec41470_7091_1_371 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1_328 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_7091_1_371 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_328 p) (ec41470_7091_1_371 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_328 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_371 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_328 p) (ec41470_7091_1_371 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_328 p) → @LE.le Real Real.instLE (ec41470_7091_1_371 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_328 p) (ec41470_7091_1_371 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1_328 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_371 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_328 p) (ec41470_7091_1_371 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1_328 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_7091_1_371 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_328 p) (ec41470_7091_1_371 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_328 p) → @LE.le Real Real.instLE (ec41470_7091_1_328 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_328 p) (ec41470_7091_1_371 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_371 p) → @LE.le Real Real.instLE (ec41470_7091_1_371 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_328 p) (ec41470_7091_1_371 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_328 p) (ec41470_7091_1_371 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_328 p) (ec41470_7091_1_371 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_371 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_328 p) (ec41470_7091_1_371 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_328 p) (ec41470_7091_1_371 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_371 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_7091_1_328 p) (ec41470_7091_1_371 p)

private theorem ec41470_7091_1_553 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_7091_1_171 ec41470_7091_1_508 ec41470_7091_1_171 ec41470_7091_1_508 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec41470_7091_1_171 ec41470_7091_1_508

private theorem ec41470_7091_1_554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_7091_1_58 (ec41470_7091_1_527 p) ec41470_7091_1_58 (ec41470_7091_1_527 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 36) ec41470_7091_1_58 (ec41470_7091_1_527 p)

private theorem ec41470_7091_1_557 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_7091_1_171 ec41470_7091_1_508 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_7091_1_171 ec41470_7091_1_508 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec41470_7091_1_171 ec41470_7091_1_508

private theorem ec41470_7091_1_558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_7091_1_58 (ec41470_7091_1_527 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_7091_1_58 (ec41470_7091_1_527 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_58 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 36) ec41470_7091_1_58 (ec41470_7091_1_527 p)

private theorem ec41470_7091_1_559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_7091_1_58 (ec41470_7091_1_527 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_7091_1_58 (ec41470_7091_1_527 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_58 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 36) ec41470_7091_1_58 (ec41470_7091_1_527 p)

private theorem ec41470_7091_1_560 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_7091_1_171 ec41470_7091_1_508 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_7091_1_171 ec41470_7091_1_508) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_171 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec41470_7091_1_171 ec41470_7091_1_508

private theorem ec41470_7091_1_562 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_7091_1_171 ec41470_7091_1_508 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_7091_1_171 ec41470_7091_1_508) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_171 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec41470_7091_1_171 ec41470_7091_1_508

private theorem ec41470_7091_1_564 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_561 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_561 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_7091_1_561

private theorem ec41470_7091_1_565 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_561 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_561 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_7091_1_561

private theorem ec41470_7091_1_566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_556 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_7091_1_556 p)

private theorem ec41470_7091_1_567 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1_561 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1_561 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1_561 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_7091_1_561

private theorem ec41470_7091_1_568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_556 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_7091_1_556 p)

private theorem ec41470_7091_1_569 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1_561 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1_561 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_7091_1_561

private theorem ec41470_7091_1_570 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_561 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_561 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1_561 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_7091_1_561

private theorem ec41470_7091_1_571 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_7091_1_101 ec41470_7091_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec41470_7091_1_101 ec41470_7091_1_528) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_101 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec41470_7091_1_101 ec41470_7091_1_528

private theorem ec41470_7091_1_574 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_7091_1_122 ec41470_7091_1_530 ec41470_7091_1_122 ec41470_7091_1_530 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec41470_7091_1_122 ec41470_7091_1_530

private theorem ec41470_7091_1_575 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_7091_1_101 ec41470_7091_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_7091_1_101 ec41470_7091_1_528 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec41470_7091_1_101 ec41470_7091_1_528

private theorem ec41470_7091_1_576 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_7091_1_101 ec41470_7091_1_528 ec41470_7091_1_101 ec41470_7091_1_528 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec41470_7091_1_101 ec41470_7091_1_528

private theorem ec41470_7091_1_577 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_7091_1_101 ec41470_7091_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec41470_7091_1_101 ec41470_7091_1_528) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_101 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec41470_7091_1_101 ec41470_7091_1_528

private theorem ec41470_7091_1_579 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_7091_1_122 ec41470_7091_1_530 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_7091_1_122 ec41470_7091_1_530 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec41470_7091_1_122 ec41470_7091_1_530

private theorem ec41470_7091_1_580 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_7091_1_122 ec41470_7091_1_530 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec41470_7091_1_122 ec41470_7091_1_530) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec41470_7091_1_122 ec41470_7091_1_530

private theorem ec41470_7091_1_581 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_7091_1_122 ec41470_7091_1_530 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec41470_7091_1_122 ec41470_7091_1_530) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec41470_7091_1_122 ec41470_7091_1_530

private theorem ec41470_7091_1_582 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_572 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_572 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_7091_1_572

private theorem ec41470_7091_1_583 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1_572 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1_572 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_7091_1_572

private theorem ec41470_7091_1_584 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_572 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_572 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_7091_1_572

private theorem ec41470_7091_1_585 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_573 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_573 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_7091_1_573

private theorem ec41470_7091_1_586 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_573 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_573 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_7091_1_573

private theorem ec41470_7091_1_587 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_7091_1_76 ec41470_7091_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_7091_1_76 ec41470_7091_1_546) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_7091_1_76 ec41470_7091_1_546

private theorem ec41470_7091_1_590 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_7091_1_76 ec41470_7091_1_546 ec41470_7091_1_76 ec41470_7091_1_546 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_7091_1_76 ec41470_7091_1_546

private theorem ec41470_7091_1_591 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_7091_1_76 ec41470_7091_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_7091_1_76 ec41470_7091_1_546) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_7091_1_76 ec41470_7091_1_546

private theorem ec41470_7091_1_593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_7091_1_124 (ec41470_7091_1_550 p) ec41470_7091_1_124 (ec41470_7091_1_550 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec41470_7091_1_124 (ec41470_7091_1_550 p)

private theorem ec41470_7091_1_595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_7091_1_124 (ec41470_7091_1_550 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_7091_1_124 (ec41470_7091_1_550 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec41470_7091_1_124 (ec41470_7091_1_550 p)

private theorem ec41470_7091_1_596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_7091_1_124 (ec41470_7091_1_550 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec41470_7091_1_124 (ec41470_7091_1_550 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_124 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec41470_7091_1_124 (ec41470_7091_1_550 p)

private theorem ec41470_7091_1_597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_7091_1_124 (ec41470_7091_1_550 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec41470_7091_1_124 (ec41470_7091_1_550 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_124 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec41470_7091_1_124 (ec41470_7091_1_550 p)

private theorem ec41470_7091_1_599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_594 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_594 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_7091_1_594 p)

private theorem ec41470_7091_1_600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_594 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_594 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_7091_1_594 p)

private theorem ec41470_7091_1_601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_594 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_594 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_7091_1_594 p)

private theorem ec41470_7091_1_610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_556 p) ec41470_7091_1_197 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_556 p) (Nat.mul (Nat.succ n) ec41470_7091_1_197) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_7091_1_556 p) ec41470_7091_1_197

private theorem ec41470_7091_1_621 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_7091_1_454) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec41470_7091_1_454 Bool.false (nat_lit 10000000000) (nat_lit 1) ec41470_7091_1_405

private theorem ec41470_7091_1_626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_67 p) ec41470_7091_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_103 p ec41470_7091_1_49 ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_334 p) (ec41470_7091_1_67 p) (ec41470_7091_1_347 p) (ec41470_7091_1_32 p))

private theorem ec41470_7091_1_629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_605 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_78 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_605 p) (ec41470_7091_1_78 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_605 p) → @LT.lt Real Real.instLT (ec41470_7091_1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_605 p) (ec41470_7091_1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1_605 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_78 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_605 p) (ec41470_7091_1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1_605 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_7091_1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_605 p) (ec41470_7091_1_78 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_605 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_78 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_605 p) (ec41470_7091_1_78 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_605 p) → @LE.le Real Real.instLE (ec41470_7091_1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_605 p) (ec41470_7091_1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1_605 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_78 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_605 p) (ec41470_7091_1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1_605 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_7091_1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_605 p) (ec41470_7091_1_78 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_605 p) → @LE.le Real Real.instLE (ec41470_7091_1_605 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_605 p) (ec41470_7091_1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_78 p) → @LE.le Real Real.instLE (ec41470_7091_1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_605 p) (ec41470_7091_1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_605 p) (ec41470_7091_1_78 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_605 p) (ec41470_7091_1_78 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_605 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_78 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_605 p) (ec41470_7091_1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_605 p) (ec41470_7091_1_78 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_605 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_78 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_7091_1_605 p) (ec41470_7091_1_78 p)

private theorem ec41470_7091_1_630 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_561 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7091_1_86) ec41470_7091_1_208 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_561 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_7091_1_86)) (Nat.mul n ec41470_7091_1_208) :=
  ec41470_7091_1_564 ec41470_7091_1_86 ec41470_7091_1_208

private theorem ec41470_7091_1_632 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1_119 ec41470_7091_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_7091_1_119 ec41470_7091_1_604) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_119 d) :=
  ec41470_7091_1_164 ec41470_7091_1_604

private theorem ec41470_7091_1_634 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1_119 ec41470_7091_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_7091_1_119 ec41470_7091_1_604) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_119 d) :=
  ec41470_7091_1_174 ec41470_7091_1_604

private theorem ec41470_7091_1_636 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1_119 ec41470_7091_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1_119 ec41470_7091_1_604 d t :=
  ec41470_7091_1_173 ec41470_7091_1_604

private theorem ec41470_7091_1_638 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1_119 ec41470_7091_1_604 ec41470_7091_1_119 ec41470_7091_1_604 :=
  ec41470_7091_1_176 ec41470_7091_1_604

private theorem ec41470_7091_1_640 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_633 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_633 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_7091_1_633

private theorem ec41470_7091_1_642 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_633 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1_633 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_7091_1_633

private theorem ec41470_7091_1_643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_477 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_443 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_477 p) → @LT.lt Real Real.instLT (ec41470_7091_1_443 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1_477 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_443 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1_477 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_7091_1_443 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_477 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_443 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_477 p) → @LE.le Real Real.instLE (ec41470_7091_1_443 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1_477 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_443 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1_477 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_7091_1_443 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_477 p) → @LE.le Real Real.instLE (ec41470_7091_1_477 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_443 p) → @LE.le Real Real.instLE (ec41470_7091_1_443 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_477 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_443 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_477 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_443 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_7091_1_477 p) (ec41470_7091_1_443 p)

private theorem ec41470_7091_1_645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1_119 (ec41470_7091_1_613 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_7091_1_119 (ec41470_7091_1_613 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_119 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_174 (ec41470_7091_1_613 p)

private theorem ec41470_7091_1_646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1_119 (ec41470_7091_1_613 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_7091_1_119 (ec41470_7091_1_613 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_119 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_164 (ec41470_7091_1_613 p)

private theorem ec41470_7091_1_647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1_119 (ec41470_7091_1_613 p) ec41470_7091_1_119 (ec41470_7091_1_613 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_176 (ec41470_7091_1_613 p)

private theorem ec41470_7091_1_651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1_119 (ec41470_7091_1_613 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1_119 (ec41470_7091_1_613 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_173 (ec41470_7091_1_613 p)

private theorem ec41470_7091_1_653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_649 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_649 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_7091_1_649 p)

private theorem ec41470_7091_1_654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_649 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_649 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_7091_1_649 p)

private theorem ec41470_7091_1_656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_477 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_443 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_477 p) → @LE.le Real Real.instLE (ec41470_7091_1_443 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1_477 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_443 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1_477 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_7091_1_443 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_477 p) → @LE.le Real Real.instLE (ec41470_7091_1_477 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1_443 p) → @LE.le Real Real.instLE (ec41470_7091_1_443 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_477 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_443 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_477 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_443 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_643 p).2.2.2.2

private theorem ec41470_7091_1_684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_556 p) ec41470_7091_1_265 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_556 p) ec41470_7091_1_313 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_556 p) (Nat.add ec41470_7091_1_265 ec41470_7091_1_313) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_7091_1_556 p) ec41470_7091_1_265 ec41470_7091_1_313

private theorem ec41470_7091_1_710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_7091_1_150 (ec41470_7091_1_674 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_7091_1_150 (ec41470_7091_1_674 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec41470_7091_1_150 (ec41470_7091_1_674 p)

private theorem ec41470_7091_1_711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_7091_1_150 (ec41470_7091_1_674 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_7091_1_150 (ec41470_7091_1_674 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_150 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec41470_7091_1_150 (ec41470_7091_1_674 p)

private theorem ec41470_7091_1_712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_7091_1_150 (ec41470_7091_1_674 p) ec41470_7091_1_150 (ec41470_7091_1_674 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec41470_7091_1_150 (ec41470_7091_1_674 p)

private theorem ec41470_7091_1_713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_7091_1_150 (ec41470_7091_1_674 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_7091_1_150 (ec41470_7091_1_674 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_150 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec41470_7091_1_150 (ec41470_7091_1_674 p)

private theorem ec41470_7091_1_714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_708 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_708 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_7091_1_708 p)

private theorem ec41470_7091_1_715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_708 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_708 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_7091_1_708 p)

private theorem ec41470_7091_1_717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_708 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_708 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_7091_1_708 p)

private theorem ec41470_7091_1_720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_708 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_708 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_708 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_7091_1_708 p)

private theorem ec41470_7091_1_721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_708 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_708 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_708 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_7091_1_708 p)

private theorem ec41470_7091_1_743 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_7091_1_114 ec41470_7091_1_410 ec41470_7091_1_70 ec41470_7091_1_316 :=
  ec41470_7091_1_484 ec41470_7091_1_70 ec41470_7091_1_41 ec41470_7091_1_316 ec41470_7091_1_483

private theorem ec41470_7091_1_755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.H p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_314 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec41470_7091_1_231 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_336 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_7091_1_348 p) (ec41470_7091_1_33 p))) (ec41470_7091_1_376 p)

private theorem ec41470_7091_1_766 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_7091_1_69 ec41470_7091_1_469 ec41470_7091_1_30 ec41470_7091_1_193 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec41470_7091_1_69 ec41470_7091_1_469 ec41470_7091_1_30 ec41470_7091_1_319 ec41470_7091_1_193 ec41470_7091_1_509

private theorem ec41470_7091_1_807 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_7091_1_171 ec41470_7091_1_508 ec41470_7091_1_118 ec41470_7091_1_409 :=
  ec41470_7091_1_557 ec41470_7091_1_118 ec41470_7091_1_41 ec41470_7091_1_409 ec41470_7091_1_553

private theorem ec41470_7091_1_812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_7091_1_58 (ec41470_7091_1_527 p) ec41470_7091_1_19 (ec41470_7091_1_460 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 36) ec41470_7091_1_58 (ec41470_7091_1_527 p) ec41470_7091_1_19 (ec41470_7091_1_100 p) (ec41470_7091_1_460 p) (ec41470_7091_1_554 p)

private theorem ec41470_7091_1_813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_7091_1_58 (ec41470_7091_1_527 p)) (ec41470_7091_1_100 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_58 ec41470_7091_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_559 p ec41470_7091_1_19 (ec41470_7091_1_100 p) (ec41470_7091_1_460 p) (ec41470_7091_1_554 p)

private theorem ec41470_7091_1_819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_78 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_230 (OAI.NumberTheory.ABC.Effective.Params.H p) ec41470_7091_1_61) (ec41470_7091_1_78 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) ec41470_7091_1_61 ((by decide +kernel))).2.1 (ec41470_7091_1_755 p)) (ec41470_7091_1_47 p).1

private theorem ec41470_7091_1_820 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_7091_1_122 ec41470_7091_1_530 ec41470_7091_1_53 ec41470_7091_1_461 :=
  ec41470_7091_1_579 ec41470_7091_1_53 ec41470_7091_1_38 ec41470_7091_1_461 ec41470_7091_1_574

private theorem ec41470_7091_1_821 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_7091_1_101 ec41470_7091_1_528 ec41470_7091_1_72 ec41470_7091_1_459 :=
  ec41470_7091_1_575 ec41470_7091_1_72 ec41470_7091_1_37 ec41470_7091_1_459 ec41470_7091_1_576

private theorem ec41470_7091_1_836 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_7091_1_114 ec41470_7091_1_410 ec41470_7091_1_23 ec41470_7091_1_217 :=
  ec41470_7091_1_484 ec41470_7091_1_23 ec41470_7091_1_38 ec41470_7091_1_217 ec41470_7091_1_743

private theorem ec41470_7091_1_837 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_7091_1_76 ec41470_7091_1_546 ec41470_7091_1_3 ec41470_7091_1_220 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_7091_1_76 ec41470_7091_1_546 ec41470_7091_1_3 ec41470_7091_1_454 ec41470_7091_1_220 ec41470_7091_1_590

private theorem ec41470_7091_1_842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_7091_1_124 (ec41470_7091_1_550 p) ec41470_7091_1_57 (ec41470_7091_1_332 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_595 p ec41470_7091_1_57 (ec41470_7091_1_355 p) (ec41470_7091_1_332 p) (ec41470_7091_1_593 p)

private theorem ec41470_7091_1_856 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1_119 ec41470_7091_1_604 ec41470_7091_1_59 ec41470_7091_1_318 :=
  ec41470_7091_1_636 ec41470_7091_1_59 ec41470_7091_1_470 ec41470_7091_1_318 ec41470_7091_1_638

private theorem ec41470_7091_1_864 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1_119 (ec41470_7091_1_613 p) ec41470_7091_1_59 (ec41470_7091_1_343 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_651 p ec41470_7091_1_59 ec41470_7091_1_470 (ec41470_7091_1_343 p) (ec41470_7091_1_647 p)

private theorem ec41470_7091_1_875 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_7091_1_171 ec41470_7091_1_508 ec41470_7091_1_55 ec41470_7091_1_317 :=
  ec41470_7091_1_557 ec41470_7091_1_55 ec41470_7091_1_45 ec41470_7091_1_317 ec41470_7091_1_807

private theorem ec41470_7091_1_885 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_7091_1_58 (ec41470_7091_1_527 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_419 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_58 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_558 p (nat_lit 1) (ec41470_7091_1_419 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec41470_7091_1_812 p)

private theorem ec41470_7091_1_891 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_7091_1_101 ec41470_7091_1_528 ec41470_7091_1_17 ec41470_7091_1_196 :=
  ec41470_7091_1_575 ec41470_7091_1_17 ec41470_7091_1_319 ec41470_7091_1_196 ec41470_7091_1_821

private theorem ec41470_7091_1_892 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_7091_1_122 ec41470_7091_1_530 ec41470_7091_1_25 ec41470_7091_1_216 :=
  ec41470_7091_1_579 ec41470_7091_1_25 ec41470_7091_1_319 ec41470_7091_1_216 ec41470_7091_1_820

private theorem ec41470_7091_1_899 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_100 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_327 p) (ec41470_7091_1_100 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_328 p) (ec41470_7091_1_327 p) (ec41470_7091_1_626 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_7091_1_327 p) (ec41470_7091_1_328 p) (ec41470_7091_1_125 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_7091_1_100 p) (ec41470_7091_1_327 p) (ec41470_7091_1_406 p))

private theorem ec41470_7091_1_901 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_7091_1_124 (ec41470_7091_1_550 p) ec41470_7091_1_12 ec41470_7091_1_188 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_595 p ec41470_7091_1_12 (ec41470_7091_1_106 p) ec41470_7091_1_188 (ec41470_7091_1_842 p)

private theorem ec41470_7091_1_908 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_7091_1_150 (ec41470_7091_1_674 p) ec41470_7091_1_109 ec41470_7091_1_544 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_710 p ec41470_7091_1_109 (ec41470_7091_1_355 p) ec41470_7091_1_544 (ec41470_7091_1_712 p)

private theorem ec41470_7091_1_937 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1_119 ec41470_7091_1_604 ec41470_7091_1_15 ec41470_7091_1_204 :=
  ec41470_7091_1_636 ec41470_7091_1_15 ec41470_7091_1_45 ec41470_7091_1_204 ec41470_7091_1_856

private theorem ec41470_7091_1_939 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_7091_1_171 ec41470_7091_1_508 ec41470_7091_1_11 ec41470_7091_1_224 :=
  ec41470_7091_1_557 ec41470_7091_1_11 ec41470_7091_1_37 ec41470_7091_1_224 ec41470_7091_1_875

private theorem ec41470_7091_1_944 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1_119 (ec41470_7091_1_613 p) ec41470_7091_1_15 ec41470_7091_1_204 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_651 p ec41470_7091_1_15 (ec41470_7091_1_106 p) ec41470_7091_1_204 (ec41470_7091_1_864 p)

private theorem ec41470_7091_1_962 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_7091_1_171 ec41470_7091_1_508) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7091_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_171 (nat_lit 1)) :=
  ec41470_7091_1_562 (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec41470_7091_1_939

private theorem ec41470_7091_1_967 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20752756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20752756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20752756) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p)

private theorem ec41470_7091_1_969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20752756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20752756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20752756) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_362 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p)

private theorem ec41470_7091_1_970 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p) ec41470_7091_1_362 (ec41470_7091_1_954 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p)

private theorem ec41470_7091_1_971 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20752756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20752756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20752756) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_362 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p)

private theorem ec41470_7091_1_972 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_968 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_7091_1_968 p)

private theorem ec41470_7091_1_973 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_968 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_7091_1_968 p)

private theorem ec41470_7091_1_974 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_968 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_7091_1_968 p)

private theorem ec41470_7091_1_975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_369 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r)

private theorem ec41470_7091_1_977 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_7091_1_968 p)

private theorem ec41470_7091_1_978 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r) ec41470_7091_1_369 (ec41470_7091_1_956 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r)

private theorem ec41470_7091_1_979 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r)

private theorem ec41470_7091_1_980 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_7091_1_968 p)

private theorem ec41470_7091_1_981 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_369 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r)

private theorem ec41470_7091_1_982 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_968 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_7091_1_968 p)

private theorem ec41470_7091_1_983 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_968 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_968 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_7091_1_968 p)

private theorem ec41470_7091_1_984 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_7091_1_968 p)

private theorem ec41470_7091_1_986 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_968 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_7091_1_968 p)

private theorem ec41470_7091_1_987 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_7091_1_985 p r)

private theorem ec41470_7091_1_988 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_7091_1_985 p r)

private theorem ec41470_7091_1_989 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_985 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_985 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_7091_1_985 p r)

private theorem ec41470_7091_1_990 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_985 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_985 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_985 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_7091_1_985 p r)

private theorem ec41470_7091_1_991 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_985 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_985 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_7091_1_985 p r)

private theorem ec41470_7091_1_992 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_985 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_985 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_7091_1_985 p r)

private theorem ec41470_7091_1_993 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_985 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_985 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_7091_1_985 p r)

private theorem ec41470_7091_1_994 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_985 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_985 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_7091_1_985 p r)

private theorem ec41470_7091_1_995 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_985 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_985 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_7091_1_985 p r)

private theorem ec41470_7091_1_999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_7091_1_150 (ec41470_7091_1_674 p) ec41470_7091_1_68 ec41470_7091_1_356 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_710 p ec41470_7091_1_68 ec41470_7091_1_319 ec41470_7091_1_356 (ec41470_7091_1_908 p)

private theorem ec41470_7091_1_1003 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_968 p) ec41470_7091_1_319 ec41470_7091_1_425 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_7091_1_319) (Nat.mul n ec41470_7091_1_425) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_974 p ec41470_7091_1_319 ec41470_7091_1_425

private theorem ec41470_7091_1_1004 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_985 p r) ec41470_7091_1_319 ec41470_7091_1_426 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_985 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_7091_1_319) (Nat.mul n ec41470_7091_1_426) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_991 p r ec41470_7091_1_319 ec41470_7091_1_426

private theorem ec41470_7091_1_1017 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_7091_1_150 (ec41470_7091_1_674 p) ec41470_7091_1_31 ec41470_7091_1_212 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_710 p ec41470_7091_1_31 ec41470_7091_1_137 ec41470_7091_1_212 (ec41470_7091_1_999 p)

private theorem ec41470_7091_1_1027 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_7091_1_150 (ec41470_7091_1_674 p)) ec41470_7091_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_150 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_711 p (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec41470_7091_1_1017 p)

private theorem ec41470_7091_1_1028 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_556 p) (Nat.add ec41470_7091_1_191 ec41470_7091_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_7091_1_556 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec41470_7091_1_100 p)) (ec41470_7091_1_419 p) ec41470_7091_1_191 ec41470_7091_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_7091_1_556 p) (ec41470_7091_1_100 p) ec41470_7091_1_159 (nat_lit 8) (ec41470_7091_1_558 p ec41470_7091_1_19 (ec41470_7091_1_100 p) (ec41470_7091_1_460 p) (ec41470_7091_1_554 p))) (ec41470_7091_1_559 p (nat_lit 1) (ec41470_7091_1_419 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec41470_7091_1_812 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_7091_1_419 p) (ec41470_7091_1_100 p) Bool.false (nat_lit 8) (nat_lit 0) (ec41470_7091_1_417 p))

private theorem ec41470_7091_1_1049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p) ec41470_7091_1_346 (ec41470_7091_1_942 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_967 p ec41470_7091_1_346 (ec41470_7091_1_353 p) (ec41470_7091_1_942 p) (ec41470_7091_1_970 p)

private theorem ec41470_7091_1_1050 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r) ec41470_7091_1_339 (ec41470_7091_1_948 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_979 p r ec41470_7091_1_339 ec41470_7091_1_41 (ec41470_7091_1_948 p r) (ec41470_7091_1_978 p r)

private theorem ec41470_7091_1_1061 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_7091_1_605 p) (ec41470_7091_1_551 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec41470_7091_1_328 p) (ec41470_7091_1_471 p) (ec41470_7091_1_371 p) (ec41470_7091_1_605 p) (ec41470_7091_1_551 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec41470_7091_1_395 p (ec41470_7091_1_471 p)) (ec41470_7091_1_605 p) (ec41470_7091_1_661 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec41470_7091_1_328 p) (ec41470_7091_1_471 p) (ec41470_7091_1_445 p) (ec41470_7091_1_543 p) (ec41470_7091_1_661 p) (ec41470_7091_1_338 p) (ec41470_7091_1_475 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec41470_7091_1_328 p) ec41470_7091_1_86 (ec41470_7091_1_543 p) (ec41470_7091_1_543 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec41470_7091_1_543 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec41470_7091_1_471 p) (ec41470_7091_1_328 p) (ec41470_7091_1_543 p) (ec41470_7091_1_445 p) (ec41470_7091_1_661 p) (ec41470_7091_1_475 p) (ec41470_7091_1_338 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec41470_7091_1_328 p) (ec41470_7091_1_543 p) ec41470_7091_1_86 (ec41470_7091_1_543 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec41470_7091_1_543 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec41470_7091_1_551 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_7091_1_471 p) (ec41470_7091_1_371 p) Bool.false (nat_lit 1) (nat_lit 0) (ec41470_7091_1_116 (ec41470_7091_1_371 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842))

private theorem ec41470_7091_1_1063 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7091_1_454 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_7091_1_76 ec41470_7091_1_546 (Nat.add ec41470_7091_1_227 ec41470_7091_1_311) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7091_1_454 (nat_lit 0) (ec41470_7091_1_97 ec41470_7091_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_7091_1_588) (ec41470_7091_1_587 ec41470_7091_1_3 ec41470_7091_1_454 ec41470_7091_1_220 ec41470_7091_1_590) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_7091_1_588 ec41470_7091_1_227 ec41470_7091_1_311 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_7091_1_588 ec41470_7091_1_182 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_7091_1_588 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7091_1_86 (nat_lit 0) ec41470_7091_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_7091_1_588) (ec41470_7091_1_591 (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_7091_1_837) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_7091_1_588 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_7091_1_86) ec41470_7091_1_454 ec41470_7091_1_152 ec41470_7091_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_7091_1_588 ec41470_7091_1_86 ec41470_7091_1_112 (nat_lit 10000000000) (ec41470_7091_1_587 (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_7091_1_837)) (ec41470_7091_1_591 ec41470_7091_1_3 ec41470_7091_1_454 ec41470_7091_1_220 ec41470_7091_1_590) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_7091_1_454 ec41470_7091_1_86 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_7091_1_405)))

private theorem ec41470_7091_1_1065 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_7091_1_454) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1_71 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec41470_7091_1_454 (ec41470_7091_1_71 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec41470_7091_1_1063

private theorem ec41470_7091_1_1066 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_71 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7091_1_454 (ec41470_7091_1_71 p) ec41470_7091_1_1063 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_7091_1_1068 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) ec41470_7091_1_60) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_281 p).1 (ec41470_7091_1_1066 p)

private theorem ec41470_7091_1_1069 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1_71 p) ec41470_7091_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_283 p).1 (ec41470_7091_1_1066 p)

private theorem ec41470_7091_1_1071 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_8 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_329 p) (ec41470_7091_1_8 p r) (ec41470_7091_1_1069 p) (ec41470_7091_1_40 p r)

private theorem ec41470_7091_1_1073 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_305 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_99 p) (ec41470_7091_1_305 p) ((ec41470_7091_1_73 p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_71 p) (ec41470_7091_1_2 p) (ec41470_7091_1_1066 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_7091_1_2 p) (ec41470_7091_1_71 p) (ec41470_7091_1_89 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_7091_1_305 p) (ec41470_7091_1_99 p) (ec41470_7091_1_520 p))

private theorem ec41470_7091_1_1074 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_328 p) (ec41470_7091_1_371 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_537 p).1 (ec41470_7091_1_626 p) ((ec41470_7091_1_349 p).2.1 ((ec41470_7091_1_280 p).1 (ec41470_7091_1_1066 p)))

private theorem ec41470_7091_1_1076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p) ec41470_7091_1_323 (ec41470_7091_1_919 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_967 p ec41470_7091_1_323 ec41470_7091_1_41 (ec41470_7091_1_919 p) (ec41470_7091_1_1049 p)

private theorem ec41470_7091_1_1077 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r) ec41470_7091_1_320 (ec41470_7091_1_906 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_979 p r ec41470_7091_1_320 ec41470_7091_1_470 (ec41470_7091_1_906 p r) (ec41470_7091_1_1050 p r)

private theorem ec41470_7091_1_1084 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p) ec41470_7091_1_307 (ec41470_7091_1_867 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_967 p ec41470_7091_1_307 ec41470_7091_1_470 (ec41470_7091_1_867 p) (ec41470_7091_1_1076 p)

private theorem ec41470_7091_1_1085 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r) ec41470_7091_1_304 (ec41470_7091_1_884 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_979 p r ec41470_7091_1_304 ec41470_7091_1_45 (ec41470_7091_1_884 p r) (ec41470_7091_1_1077 p r)

private theorem ec41470_7091_1_1091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130264343586921752520958159625691335564152064000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130264343586921752520958159625691335564152064000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130264343586921752520958159625691335564152064000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)

private theorem ec41470_7091_1_1093 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130264343586921752520958159625691335564152064000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130264343586921752520958159625691335564152064000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130264343586921752520958159625691335564152064000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)

private theorem ec41470_7091_1_1094 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 130264343586921752520958159625691335564152064000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 130264343586921752520958159625691335564152064000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 130264343586921752520958159625691335564152064000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)

private theorem ec41470_7091_1_1095 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)

private theorem ec41470_7091_1_1096 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_7091_1_1092 p r)

private theorem ec41470_7091_1_1097 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_7091_1_1092 p r)

private theorem ec41470_7091_1_1098 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_7091_1_1092 p r)

private theorem ec41470_7091_1_1099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec41470_7091_1_1092 p r)

private theorem ec41470_7091_1_1100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_7091_1_1092 p r)

private theorem ec41470_7091_1_1101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_7091_1_1092 p r)

private theorem ec41470_7091_1_1102 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_7091_1_1092 p r)

private theorem ec41470_7091_1_1103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_7091_1_1092 p r)

private theorem ec41470_7091_1_1104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_7091_1_1092 p r)

private theorem ec41470_7091_1_1105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_7091_1_1092 p r)

private theorem ec41470_7091_1_1106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_7091_1_1092 p r)

private theorem ec41470_7091_1_1108 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) ec41470_7091_1_86 ec41470_7091_1_681 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_7091_1_86) (Nat.mul n ec41470_7091_1_681) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1104 p r ec41470_7091_1_86 ec41470_7091_1_681

private theorem ec41470_7091_1_1109 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p) ec41470_7091_1_296 (ec41470_7091_1_851 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_967 p ec41470_7091_1_296 ec41470_7091_1_39 (ec41470_7091_1_851 p) (ec41470_7091_1_1084 p)

private theorem ec41470_7091_1_1110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r) ec41470_7091_1_298 (ec41470_7091_1_866 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_979 p r ec41470_7091_1_298 ec41470_7091_1_38 (ec41470_7091_1_866 p r) (ec41470_7091_1_1085 p r)

private theorem ec41470_7091_1_1112 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p) ec41470_7091_1_279 (ec41470_7091_1_843 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_967 p ec41470_7091_1_279 ec41470_7091_1_45 (ec41470_7091_1_843 p) (ec41470_7091_1_1109 p)

private theorem ec41470_7091_1_1113 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r) ec41470_7091_1_278 (ec41470_7091_1_850 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_979 p r ec41470_7091_1_278 ec41470_7091_1_37 (ec41470_7091_1_850 p r) (ec41470_7091_1_1110 p r)

private theorem ec41470_7091_1_1114 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r)) ec41470_7091_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_369 ec41470_7091_1_278) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_975 p r ec41470_7091_1_278 ec41470_7091_1_37 (ec41470_7091_1_850 p r) (ec41470_7091_1_1110 p r)

private theorem ec41470_7091_1_1115 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_605 p) (ec41470_7091_1_78 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_629 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_551 p) (ec41470_7091_1_605 p) (ec41470_7091_1_1074 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_7091_1_605 p) (ec41470_7091_1_551 p) (ec41470_7091_1_1061 p))) (ec41470_7091_1_819 p)

private theorem ec41470_7091_1_1116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_51 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_158 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_655 p) (ec41470_7091_1_51 p) (ec41470_7091_1_1115 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_7091_1_51 p) (ec41470_7091_1_655 p) (ec41470_7091_1_80 p))) (ec41470_7091_1_755 p)

private theorem ec41470_7091_1_1117 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p) ec41470_7091_1_258 (ec41470_7091_1_824 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_967 p ec41470_7091_1_258 ec41470_7091_1_38 (ec41470_7091_1_824 p) (ec41470_7091_1_1112 p)

private theorem ec41470_7091_1_1118 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r) ec41470_7091_1_237 (ec41470_7091_1_828 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_979 p r ec41470_7091_1_237 (ec41470_7091_1_355 p) (ec41470_7091_1_828 p r) (ec41470_7091_1_1113 p r)

private theorem ec41470_7091_1_1119 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p)) ec41470_7091_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_362 ec41470_7091_1_206) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_969 p ec41470_7091_1_206 ec41470_7091_1_37 (ec41470_7091_1_795 p) (ec41470_7091_1_1117 p)

private theorem ec41470_7091_1_1120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p) ec41470_7091_1_206 (ec41470_7091_1_795 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_967 p ec41470_7091_1_206 ec41470_7091_1_37 (ec41470_7091_1_795 p) (ec41470_7091_1_1117 p)

private theorem ec41470_7091_1_1121 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r) ec41470_7091_1_203 (ec41470_7091_1_796 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_979 p r ec41470_7091_1_203 (ec41470_7091_1_74 p r) (ec41470_7091_1_796 p) (ec41470_7091_1_1118 p r)

private theorem ec41470_7091_1_1123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p) ec41470_7091_1_178 (ec41470_7091_1_773 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_967 p ec41470_7091_1_178 (ec41470_7091_1_106 p) (ec41470_7091_1_773 p) (ec41470_7091_1_1120 p)

private theorem ec41470_7091_1_1124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p)) (ec41470_7091_1_106 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_362 ec41470_7091_1_178) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_969 p ec41470_7091_1_178 (ec41470_7091_1_106 p) (ec41470_7091_1_773 p) (ec41470_7091_1_1120 p)

private theorem ec41470_7091_1_1125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r) ec41470_7091_1_163 (ec41470_7091_1_774 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_979 p r ec41470_7091_1_163 (ec41470_7091_1_106 p) (ec41470_7091_1_774 p) (ec41470_7091_1_1121 p r)

private theorem ec41470_7091_1_1126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r)) (ec41470_7091_1_106 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_369 ec41470_7091_1_163) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_975 p r ec41470_7091_1_163 (ec41470_7091_1_106 p) (ec41470_7091_1_774 p) (ec41470_7091_1_1121 p r)

private theorem ec41470_7091_1_1127 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p)) ec41470_7091_1_319 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_362 ec41470_7091_1_117) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_969 p ec41470_7091_1_117 ec41470_7091_1_319 (ec41470_7091_1_722 p) (ec41470_7091_1_1123 p)

private theorem ec41470_7091_1_1128 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7091_1_319) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_362 ec41470_7091_1_117) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_971 p ec41470_7091_1_117 ec41470_7091_1_319 (ec41470_7091_1_722 p) (ec41470_7091_1_1123 p)

private theorem ec41470_7091_1_1129 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p) ec41470_7091_1_117 (ec41470_7091_1_722 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_967 p ec41470_7091_1_117 ec41470_7091_1_319 (ec41470_7091_1_722 p) (ec41470_7091_1_1123 p)

private theorem ec41470_7091_1_1130 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_301 p) (ec41470_7091_1_264 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_436 p).1 (ec41470_7091_1_1073 p) (ec41470_7091_1_1116 p)

private theorem ec41470_7091_1_1131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7091_1_319) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_369 ec41470_7091_1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_981 p r ec41470_7091_1_110 ec41470_7091_1_319 (ec41470_7091_1_716 p) (ec41470_7091_1_1125 p r)

private theorem ec41470_7091_1_1132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r) ec41470_7091_1_110 (ec41470_7091_1_716 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_979 p r ec41470_7091_1_110 ec41470_7091_1_319 (ec41470_7091_1_716 p) (ec41470_7091_1_1125 p r)

private theorem ec41470_7091_1_1133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r)) ec41470_7091_1_319 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_369 ec41470_7091_1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_975 p r ec41470_7091_1_110 ec41470_7091_1_319 (ec41470_7091_1_716 p) (ec41470_7091_1_1125 p r)

private theorem ec41470_7091_1_1134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p) ec41470_7091_1_75 (ec41470_7091_1_606 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_967 p ec41470_7091_1_75 (ec41470_7091_1_357 p) (ec41470_7091_1_606 p) (ec41470_7091_1_1129 p)

private theorem ec41470_7091_1_1135 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r) ec41470_7091_1_77 (ec41470_7091_1_607 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_979 p r ec41470_7091_1_77 (ec41470_7091_1_357 p) (ec41470_7091_1_607 p) (ec41470_7091_1_1132 p r)

private theorem ec41470_7091_1_1137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p) ec41470_7091_1_1 (ec41470_7091_1_552 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_967 p ec41470_7091_1_1 ec41470_7091_1_86 (ec41470_7091_1_552 p) (ec41470_7091_1_1134 p)

private theorem ec41470_7091_1_1138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r) ec41470_7091_1_20 ec41470_7091_1_211 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_979 p r ec41470_7091_1_20 (ec41470_7091_1_539 p) ec41470_7091_1_211 (ec41470_7091_1_1135 p r)

private theorem ec41470_7091_1_1139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1_477 p) (ec41470_7091_1_443 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1_643 p).1 (ec41470_7091_1_1130 p) ((ec41470_7091_1_438 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 36) ec41470_7091_1_58 (ec41470_7091_1_527 p) ec41470_7091_1_437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_419 p) (nat_lit 0) ec41470_7091_1_111 (ec41470_7091_1_566 p) (ec41470_7091_1_885 p) (nat_lit 0) ((by decide +kernel)) (ec41470_7091_1_684 p Bool.true Bool.false (ec41470_7091_1_610 p Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_7091_1_556 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_100 p) (nat_lit 0) ec41470_7091_1_155 (ec41470_7091_1_568 p) (ec41470_7091_1_813 p) (ec41470_7091_1_899 p))) (ec41470_7091_1_1028 p))))

private theorem ec41470_7091_1_1140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_670 (ec41470_7091_1_1089 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_670 (ec41470_7091_1_456 p) (ec41470_7091_1_1089 p r) (ec41470_7091_1_1095 p r)

private theorem ec41470_7091_1_1141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1_561 (Nat.add ec41470_7091_1_423 ec41470_7091_1_692) (Bool.or Bool.true Bool.true) :=
  ec41470_7091_1_567 ec41470_7091_1_423 ec41470_7091_1_692 Bool.true Bool.true (ec41470_7091_1_569 ec41470_7091_1_399 Bool.true (nat_lit 12799) (ec41470_7091_1_570 ec41470_7091_1_133 ec41470_7091_1_94 ec41470_7091_1_235 ec41470_7091_1_275 (ec41470_7091_1_630 (nat_lit 69) ec41470_7091_1_962) (ec41470_7091_1_565 ec41470_7091_1_37 ec41470_7091_1_244 (nat_lit 100) (ec41470_7091_1_560 ec41470_7091_1_11 ec41470_7091_1_37 ec41470_7091_1_224 ec41470_7091_1_875)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec41470_7091_1_101 ec41470_7091_1_528 (Nat.add ec41470_7091_1_367 ec41470_7091_1_390) ec41470_7091_1_133 ec41470_7091_1_94 (Nat.mul (nat_lit 69) ec41470_7091_1_180) (Nat.mul (nat_lit 100) ec41470_7091_1_256) (ec41470_7091_1_586 ec41470_7091_1_86 ec41470_7091_1_180 (nat_lit 69) (ec41470_7091_1_571 (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec41470_7091_1_891)) (ec41470_7091_1_585 ec41470_7091_1_37 ec41470_7091_1_256 (nat_lit 100) (ec41470_7091_1_577 ec41470_7091_1_72 ec41470_7091_1_37 ec41470_7091_1_459 ec41470_7091_1_576)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_7091_1_573 ec41470_7091_1_367 ec41470_7091_1_390 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_7091_1_573 ec41470_7091_1_133 ec41470_7091_1_337 ec41470_7091_1_190 ec41470_7091_1_245 (ec41470_7091_1_585 ec41470_7091_1_86 ec41470_7091_1_154 (nat_lit 69) (ec41470_7091_1_577 (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec41470_7091_1_891)) (ec41470_7091_1_586 ec41470_7091_1_319 ec41470_7091_1_195 (nat_lit 100) (ec41470_7091_1_571 ec41470_7091_1_17 ec41470_7091_1_319 ec41470_7091_1_196 ec41470_7091_1_821)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_7091_1_573 ec41470_7091_1_360 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_7091_1_573 ec41470_7091_1_319 ec41470_7091_1_37 ec41470_7091_1_198 ec41470_7091_1_257 (ec41470_7091_1_577 ec41470_7091_1_17 ec41470_7091_1_319 ec41470_7091_1_196 ec41470_7091_1_821) (ec41470_7091_1_571 ec41470_7091_1_72 ec41470_7091_1_37 ec41470_7091_1_459 ec41470_7091_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec41470_7091_1_567 ec41470_7091_1_452 ec41470_7091_1_545 Bool.true Bool.false (ec41470_7091_1_569 ec41470_7091_1_430 Bool.true (nat_lit 99) (ec41470_7091_1_570 ec41470_7091_1_139 ec41470_7091_1_82 ec41470_7091_1_243 ec41470_7091_1_302 (ec41470_7091_1_630 (nat_lit 20493) ec41470_7091_1_962) (ec41470_7091_1_565 ec41470_7091_1_41 ec41470_7091_1_294 (nat_lit 1280) (ec41470_7091_1_560 ec41470_7091_1_118 ec41470_7091_1_41 ec41470_7091_1_409 ec41470_7091_1_553)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec41470_7091_1_114 ec41470_7091_1_410 (Nat.add ec41470_7091_1_392 ec41470_7091_1_407) ec41470_7091_1_139 ec41470_7091_1_82 (Nat.mul (nat_lit 20493) ec41470_7091_1_181) (Nat.mul (nat_lit 1280) ec41470_7091_1_252) (ec41470_7091_1_496 ec41470_7091_1_86 ec41470_7091_1_181 (nat_lit 20493) (ec41470_7091_1_486 (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec41470_7091_1_836)) (ec41470_7091_1_492 ec41470_7091_1_41 ec41470_7091_1_252 (nat_lit 1280) (ec41470_7091_1_481 ec41470_7091_1_70 ec41470_7091_1_41 ec41470_7091_1_316 ec41470_7091_1_483)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_7091_1_482 ec41470_7091_1_392 ec41470_7091_1_407 Bool.true Bool.false (ec41470_7091_1_493 ec41470_7091_1_359 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_7091_1_482 ec41470_7091_1_139 ec41470_7091_1_92 ec41470_7091_1_218 ec41470_7091_1_253 (ec41470_7091_1_492 ec41470_7091_1_86 ec41470_7091_1_165 (nat_lit 20493) (ec41470_7091_1_481 (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec41470_7091_1_836)) (ec41470_7091_1_496 ec41470_7091_1_38 ec41470_7091_1_215 (nat_lit 12800) (ec41470_7091_1_486 ec41470_7091_1_23 ec41470_7091_1_38 ec41470_7091_1_217 ec41470_7091_1_743)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec41470_7091_1_122 ec41470_7091_1_530 (Nat.add ec41470_7091_1_393 ec41470_7091_1_422) ec41470_7091_1_139 ec41470_7091_1_92 (Nat.mul (nat_lit 20493) ec41470_7091_1_162) (Nat.mul (nat_lit 12800) ec41470_7091_1_261) (ec41470_7091_1_584 ec41470_7091_1_86 ec41470_7091_1_162 (nat_lit 20493) (ec41470_7091_1_581 (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec41470_7091_1_892)) (ec41470_7091_1_582 ec41470_7091_1_38 ec41470_7091_1_261 (nat_lit 12800) (ec41470_7091_1_580 ec41470_7091_1_53 ec41470_7091_1_38 ec41470_7091_1_461 ec41470_7091_1_574)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_7091_1_572 ec41470_7091_1_393 ec41470_7091_1_422 Bool.true Bool.false (ec41470_7091_1_583 ec41470_7091_1_370 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_7091_1_572 ec41470_7091_1_133 ec41470_7091_1_337 ec41470_7091_1_221 ec41470_7091_1_251 (ec41470_7091_1_582 ec41470_7091_1_86 ec41470_7091_1_167 (nat_lit 69) (ec41470_7091_1_580 (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec41470_7091_1_892)) (ec41470_7091_1_584 ec41470_7091_1_319 ec41470_7091_1_219 (nat_lit 100) (ec41470_7091_1_581 ec41470_7091_1_25 ec41470_7091_1_319 ec41470_7091_1_216 ec41470_7091_1_820)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec41470_7091_1_583 ec41470_7091_1_398 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec41470_7091_1_572 ec41470_7091_1_342 ec41470_7091_1_91 ec41470_7091_1_234 ec41470_7091_1_276 (ec41470_7091_1_582 ec41470_7091_1_319 ec41470_7091_1_200 (nat_lit 594) (ec41470_7091_1_580 ec41470_7091_1_25 ec41470_7091_1_319 ec41470_7091_1_216 ec41470_7091_1_820)) (ec41470_7091_1_584 ec41470_7091_1_38 ec41470_7091_1_260 (nat_lit 256) (ec41470_7091_1_581 ec41470_7091_1_53 ec41470_7091_1_38 ec41470_7091_1_461 ec41470_7091_1_574)) ec41470_7091_1_232)))))) (ec41470_7091_1_493 ec41470_7091_1_384 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_7091_1_482 ec41470_7091_1_98 ec41470_7091_1_41 ec41470_7091_1_250 ec41470_7091_1_248 (ec41470_7091_1_492 ec41470_7091_1_38 ec41470_7091_1_225 (nat_lit 10) (ec41470_7091_1_481 ec41470_7091_1_23 ec41470_7091_1_38 ec41470_7091_1_217 ec41470_7091_1_743)) (ec41470_7091_1_486 ec41470_7091_1_70 ec41470_7091_1_41 ec41470_7091_1_316 ec41470_7091_1_483) ec41470_7091_1_131)))))) (ec41470_7091_1_569 ec41470_7091_1_533 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_7091_1_561 ec41470_7091_1_192 ec41470_7091_1_45 ec41470_7091_1_424 ec41470_7091_1_277 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec41470_7091_1_561 ec41470_7091_1_83 ec41470_7091_1_41 ec41470_7091_1_269 ec41470_7091_1_295 (ec41470_7091_1_564 ec41470_7091_1_37 ec41470_7091_1_246 (nat_lit 10) (ec41470_7091_1_562 ec41470_7091_1_11 ec41470_7091_1_37 ec41470_7091_1_224 ec41470_7091_1_875)) (ec41470_7091_1_562 ec41470_7091_1_118 ec41470_7091_1_41 ec41470_7091_1_409 ec41470_7091_1_553)) (ec41470_7091_1_560 ec41470_7091_1_55 ec41470_7091_1_45 ec41470_7091_1_317 ec41470_7091_1_807) ec41470_7091_1_228)))

private theorem ec41470_7091_1_1142 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_7091_1_37 ec41470_7091_1_319 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_429 ec41470_7091_1_488) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_989 p r ec41470_7091_1_319 ec41470_7091_1_37 ec41470_7091_1_429 ec41470_7091_1_488 (ec41470_7091_1_1131 p r) (ec41470_7091_1_1114 p r)

private theorem ec41470_7091_1_1143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_429 ec41470_7091_1_488) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1142 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_7091_1_1144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.mul (Nat.succ (nat_lit 57599)) ec41470_7091_1_665) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_984 p ec41470_7091_1_665 Bool.false (nat_lit 57599) (ec41470_7091_1_982 p ec41470_7091_1_470 (ec41470_7091_1_106 p) ec41470_7091_1_515 ec41470_7091_1_448 (ec41470_7091_1_971 p ec41470_7091_1_307 ec41470_7091_1_470 (ec41470_7091_1_867 p) (ec41470_7091_1_1076 p)) (ec41470_7091_1_1124 p) (ec41470_7091_1_1065 p))

private theorem ec41470_7091_1_1145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_7091_1_342 ec41470_7091_1_91 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_444 ec41470_7091_1_511) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_993 p r ec41470_7091_1_342 ec41470_7091_1_91 ec41470_7091_1_444 ec41470_7091_1_511 (ec41470_7091_1_995 p r ec41470_7091_1_319 ec41470_7091_1_429 (nat_lit 594) (ec41470_7091_1_1131 p r)) (ec41470_7091_1_991 p r ec41470_7091_1_38 ec41470_7091_1_501 (nat_lit 256) (ec41470_7091_1_975 p r ec41470_7091_1_298 ec41470_7091_1_38 (ec41470_7091_1_866 p r) (ec41470_7091_1_1085 p r)))

private theorem ec41470_7091_1_1146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_444 ec41470_7091_1_511) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1145 p r ec41470_7091_1_232

private theorem ec41470_7091_1_1147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.mul (Nat.succ (nat_lit 2748799)) ec41470_7091_1_641) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_988 p r ec41470_7091_1_641 Bool.false (nat_lit 2748799) (ec41470_7091_1_1143 p r)

private theorem ec41470_7091_1_1148 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_985 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_357 p) ec41470_7091_1_37) (Nat.add ec41470_7091_1_412 ec41470_7091_1_488) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_990 p r (ec41470_7091_1_357 p) ec41470_7091_1_37 ec41470_7091_1_412 ec41470_7091_1_488 (ec41470_7091_1_975 p r ec41470_7091_1_77 (ec41470_7091_1_357 p) (ec41470_7091_1_607 p) (ec41470_7091_1_1132 p r)) (ec41470_7091_1_1114 p r)

private theorem ec41470_7091_1_1149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_355 p) (ec41470_7091_1_166 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_463 ec41470_7091_1_474) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_989 p r (ec41470_7091_1_166 p) (ec41470_7091_1_355 p) ec41470_7091_1_463 ec41470_7091_1_474 (ec41470_7091_1_995 p r (ec41470_7091_1_106 p) ec41470_7091_1_450 (nat_lit 300) (ec41470_7091_1_981 p r ec41470_7091_1_163 (ec41470_7091_1_106 p) (ec41470_7091_1_774 p) (ec41470_7091_1_1121 p r))) (ec41470_7091_1_975 p r ec41470_7091_1_237 (ec41470_7091_1_355 p) (ec41470_7091_1_828 p r) (ec41470_7091_1_1113 p r))

private theorem ec41470_7091_1_1150 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_463 ec41470_7091_1_474) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1149 p r (ec41470_7091_1_286 p)

private theorem ec41470_7091_1_1151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.mul (Nat.succ (nat_lit 10749)) ec41470_7091_1_664) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_988 p r ec41470_7091_1_664 Bool.false (nat_lit 10749) (ec41470_7091_1_1146 p r)

private theorem ec41470_7091_1_1152 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) ec41470_7091_1_768 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_672 ec41470_7091_1_768) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_980 p ec41470_7091_1_672 ec41470_7091_1_768 Bool.false Bool.false (ec41470_7091_1_1144 p)

private theorem ec41470_7091_1_1153 :
    @LT.lt Real Real.instLT ec41470_7091_1_138 ec41470_7091_1_96 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec41470_7091_1_171 ec41470_7091_1_508 (Nat.add ec41470_7091_1_423 ec41470_7091_1_692) ec41470_7091_1_138 ec41470_7091_1_96 (Nat.mul (nat_lit 5865) ec41470_7091_1_189) (Nat.mul (nat_lit 256) ec41470_7091_1_267) (ec41470_7091_1_565 ec41470_7091_1_86 ec41470_7091_1_189 (nat_lit 5865) (ec41470_7091_1_560 (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec41470_7091_1_939)) (ec41470_7091_1_564 ec41470_7091_1_45 ec41470_7091_1_267 (nat_lit 256) (ec41470_7091_1_562 ec41470_7091_1_55 ec41470_7091_1_45 ec41470_7091_1_317 ec41470_7091_1_807)) (nat_lit 499) ((by decide +kernel)) ec41470_7091_1_1141

private theorem ec41470_7091_1_1154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec41470_7091_1_37 ec41470_7091_1_319 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_428 ec41470_7091_1_457) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_973 p ec41470_7091_1_319 ec41470_7091_1_37 ec41470_7091_1_428 ec41470_7091_1_457 (ec41470_7091_1_1128 p) (ec41470_7091_1_1119 p)

private theorem ec41470_7091_1_1155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_428 ec41470_7091_1_457) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_1154 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_7091_1_1156 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_7091_1_644) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_988 p r ec41470_7091_1_644 Bool.false (nat_lit 3199) (ec41470_7091_1_1150 p r)

private theorem ec41470_7091_1_1157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec41470_7091_1_342 ec41470_7091_1_91 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_447 ec41470_7091_1_489) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_982 p ec41470_7091_1_342 ec41470_7091_1_91 ec41470_7091_1_447 ec41470_7091_1_489 (ec41470_7091_1_977 p ec41470_7091_1_319 ec41470_7091_1_428 (nat_lit 594) (ec41470_7091_1_1128 p)) (ec41470_7091_1_974 p ec41470_7091_1_38 ec41470_7091_1_478 (nat_lit 256) (ec41470_7091_1_969 p ec41470_7091_1_258 ec41470_7091_1_38 (ec41470_7091_1_824 p) (ec41470_7091_1_1112 p)))

private theorem ec41470_7091_1_1158 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_447 ec41470_7091_1_489) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_1157 p ec41470_7091_1_232

private theorem ec41470_7091_1_1159 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.mul (Nat.succ (nat_lit 547199)) ec41470_7091_1_622) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_984 p ec41470_7091_1_622 Bool.false (nat_lit 547199) (ec41470_7091_1_1155 p)

private theorem ec41470_7091_1_1161 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) ec41470_7091_1_879 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_671 ec41470_7091_1_879) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_987 p r ec41470_7091_1_671 ec41470_7091_1_879 Bool.false Bool.false (ec41470_7091_1_1151 p r)

private theorem ec41470_7091_1_1162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) ec41470_7091_1_652 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_658 ec41470_7091_1_652) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_987 p r ec41470_7091_1_658 ec41470_7091_1_652 Bool.false Bool.false (ec41470_7091_1_1156 p r)

private theorem ec41470_7091_1_1163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_985 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_74 p r) ec41470_7091_1_333) (Nat.add ec41470_7091_1_468 ec41470_7091_1_442) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_990 p r (ec41470_7091_1_74 p r) ec41470_7091_1_333 ec41470_7091_1_468 ec41470_7091_1_442 (ec41470_7091_1_975 p r ec41470_7091_1_203 (ec41470_7091_1_74 p r) (ec41470_7091_1_796 p) (ec41470_7091_1_1118 p r)) (ec41470_7091_1_1004 p r (nat_lit 8) (ec41470_7091_1_1133 p r))

private theorem ec41470_7091_1_1164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec41470_7091_1_45 ec41470_7091_1_192 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_679 ec41470_7091_1_491) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_973 p ec41470_7091_1_192 ec41470_7091_1_45 ec41470_7091_1_679 ec41470_7091_1_491 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_7091_1_968 p) ec41470_7091_1_83 ec41470_7091_1_41 ec41470_7091_1_476 ec41470_7091_1_524 (ec41470_7091_1_977 p ec41470_7091_1_37 ec41470_7091_1_467 (nat_lit 10) (ec41470_7091_1_971 p ec41470_7091_1_206 ec41470_7091_1_37 (ec41470_7091_1_795 p) (ec41470_7091_1_1117 p))) (ec41470_7091_1_971 p ec41470_7091_1_323 ec41470_7091_1_41 (ec41470_7091_1_919 p) (ec41470_7091_1_1049 p))) (ec41470_7091_1_969 p ec41470_7091_1_279 ec41470_7091_1_45 (ec41470_7091_1_843 p) (ec41470_7091_1_1109 p))

private theorem ec41470_7091_1_1165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_679 ec41470_7091_1_491) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_1164 p ec41470_7091_1_228

private theorem ec41470_7091_1_1166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.mul (Nat.succ (nat_lit 2249)) ec41470_7091_1_650) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_984 p ec41470_7091_1_650 Bool.false (nat_lit 2249) (ec41470_7091_1_1158 p)

private theorem ec41470_7091_1_1167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1_633 (Nat.add ec41470_7091_1_199 ec41470_7091_1_262) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_7091_1_633 ec41470_7091_1_138 ec41470_7091_1_96 ec41470_7091_1_199 ec41470_7091_1_262 (ec41470_7091_1_642 ec41470_7091_1_86 ec41470_7091_1_172 (nat_lit 5865) (ec41470_7091_1_632 (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec41470_7091_1_937)) (ec41470_7091_1_640 ec41470_7091_1_45 ec41470_7091_1_207 (nat_lit 256) (ec41470_7091_1_634 ec41470_7091_1_15 ec41470_7091_1_45 ec41470_7091_1_204 ec41470_7091_1_856)) ec41470_7091_1_1153

private theorem ec41470_7091_1_1168 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1_633 ec41470_7091_1_389 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1_633 (Nat.add ec41470_7091_1_365 ec41470_7091_1_389) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_7091_1_633 ec41470_7091_1_365 ec41470_7091_1_389 Bool.true Bool.false ec41470_7091_1_1167

private theorem ec41470_7091_1_1169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_7091_1_74 p r) (ec41470_7091_1_539 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_466 ec41470_7091_1_401) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_993 p r (ec41470_7091_1_74 p r) (ec41470_7091_1_539 p) ec41470_7091_1_466 ec41470_7091_1_401 (ec41470_7091_1_981 p r ec41470_7091_1_203 (ec41470_7091_1_74 p r) (ec41470_7091_1_796 p) (ec41470_7091_1_1118 p r)) (ec41470_7091_1_975 p r ec41470_7091_1_20 (ec41470_7091_1_539 p) ec41470_7091_1_211 (ec41470_7091_1_1135 p r))

private theorem ec41470_7091_1_1170 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.mul (Nat.succ (nat_lit 57599)) ec41470_7091_1_776) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_984 p ec41470_7091_1_776 Bool.false (nat_lit 57599) (ec41470_7091_1_1165 p)

private theorem ec41470_7091_1_1171 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) ec41470_7091_1_738 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_660 ec41470_7091_1_738) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_980 p ec41470_7091_1_660 ec41470_7091_1_738 Bool.false Bool.true (ec41470_7091_1_1166 p)

private theorem ec41470_7091_1_1172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_7091_1_540 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_353 p) ec41470_7091_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_381 ec41470_7091_1_702) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_986 p (ec41470_7091_1_540 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_353 p) ec41470_7091_1_39) ec41470_7091_1_381 ec41470_7091_1_702 (ec41470_7091_1_971 p (nat_lit 1) (ec41470_7091_1_540 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20752756)) (ec41470_7091_1_1137 p)) (ec41470_7091_1_983 p (ec41470_7091_1_353 p) ec41470_7091_1_39 ec41470_7091_1_535 ec41470_7091_1_500 (ec41470_7091_1_969 p ec41470_7091_1_346 (ec41470_7091_1_353 p) (ec41470_7091_1_942 p) (ec41470_7091_1_970 p)) (ec41470_7091_1_969 p ec41470_7091_1_296 ec41470_7091_1_39 (ec41470_7091_1_851 p) (ec41470_7091_1_1084 p)))

private theorem ec41470_7091_1_1173 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_7091_1_357 p) (ec41470_7091_1_160 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_464 ec41470_7091_1_413) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_973 p (ec41470_7091_1_160 p) (ec41470_7091_1_357 p) ec41470_7091_1_464 ec41470_7091_1_413 (ec41470_7091_1_977 p (ec41470_7091_1_106 p) ec41470_7091_1_441 (nat_lit 214) (ec41470_7091_1_971 p ec41470_7091_1_178 (ec41470_7091_1_106 p) (ec41470_7091_1_773 p) (ec41470_7091_1_1120 p))) (ec41470_7091_1_969 p ec41470_7091_1_75 (ec41470_7091_1_357 p) (ec41470_7091_1_606 p) (ec41470_7091_1_1129 p))

private theorem ec41470_7091_1_1174 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_464 ec41470_7091_1_413) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_1173 p (ec41470_7091_1_288 p)

private theorem ec41470_7091_1_1175 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_357 p) (ec41470_7091_1_160 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_418 ec41470_7091_1_458) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_994 p r (ec41470_7091_1_357 p) (ec41470_7091_1_160 p) ec41470_7091_1_418 ec41470_7091_1_458 (ec41470_7091_1_981 p r ec41470_7091_1_77 (ec41470_7091_1_357 p) (ec41470_7091_1_607 p) (ec41470_7091_1_1132 p r)) (ec41470_7091_1_991 p r (ec41470_7091_1_106 p) ec41470_7091_1_449 (nat_lit 214) (ec41470_7091_1_1126 p r))

private theorem ec41470_7091_1_1176 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_418 ec41470_7091_1_458) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1175 p r (ec41470_7091_1_288 p)

private theorem ec41470_7091_1_1177 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) ec41470_7091_1_678 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_780 ec41470_7091_1_678) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_980 p ec41470_7091_1_780 ec41470_7091_1_678 Bool.false Bool.false (ec41470_7091_1_1170 p)

private theorem ec41470_7091_1_1178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1_633 (Nat.add ec41470_7091_1_365 ec41470_7091_1_389) (Bool.or Bool.true Bool.false) :=
  ec41470_7091_1_1168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_7091_1_633 ec41470_7091_1_363 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_7091_1_633 ec41470_7091_1_45 ec41470_7091_1_470 ec41470_7091_1_194 ec41470_7091_1_241 (ec41470_7091_1_632 ec41470_7091_1_15 ec41470_7091_1_45 ec41470_7091_1_204 ec41470_7091_1_856) (ec41470_7091_1_634 ec41470_7091_1_59 ec41470_7091_1_470 ec41470_7091_1_318 ec41470_7091_1_638) ec41470_7091_1_621))

private theorem ec41470_7091_1_1179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_7091_1_617) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_984 p ec41470_7091_1_617 Bool.false (nat_lit 3199) (ec41470_7091_1_1174 p)

private theorem ec41470_7091_1_1180 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_7091_1_616) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_988 p r ec41470_7091_1_616 Bool.false (nat_lit 3199) (ec41470_7091_1_1176 p r)

private theorem ec41470_7091_1_1181 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) ec41470_7091_1_833 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_625 ec41470_7091_1_833) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_980 p ec41470_7091_1_625 ec41470_7091_1_833 Bool.false Bool.false (ec41470_7091_1_1179 p)

private theorem ec41470_7091_1_1182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) ec41470_7091_1_818 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_624 ec41470_7091_1_818) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_987 p r ec41470_7091_1_624 ec41470_7091_1_818 Bool.false Bool.false (ec41470_7091_1_1180 p r)

private theorem ec41470_7091_1_1183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_7091_1_133 ec41470_7091_1_337 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_416 ec41470_7091_1_446) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_972 p ec41470_7091_1_133 ec41470_7091_1_337 ec41470_7091_1_416 ec41470_7091_1_446 (ec41470_7091_1_977 p ec41470_7091_1_86 ec41470_7091_1_403 (nat_lit 69) (ec41470_7091_1_971 p ec41470_7091_1_1 ec41470_7091_1_86 (ec41470_7091_1_552 p) (ec41470_7091_1_1134 p))) (ec41470_7091_1_1003 p (nat_lit 100) (ec41470_7091_1_1127 p))

private theorem ec41470_7091_1_1184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_416 ec41470_7091_1_446) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_1183 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_7091_1_1185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_466 ec41470_7091_1_401) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1169 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_7091_1_8 p r) (ec41470_7091_1_531 p) (ec41470_7091_1_34 p r).2.1 (ec41470_7091_1_1071 p r))

private theorem ec41470_7091_1_1186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_540 p) ec41470_7091_1_333) (Nat.add ec41470_7091_1_379 ec41470_7091_1_440) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_983 p (ec41470_7091_1_540 p) ec41470_7091_1_333 ec41470_7091_1_379 ec41470_7091_1_440 (ec41470_7091_1_969 p (nat_lit 1) (ec41470_7091_1_540 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20752756)) (ec41470_7091_1_1137 p)) (ec41470_7091_1_1003 p (nat_lit 8) (ec41470_7091_1_1127 p))

private theorem ec41470_7091_1_1187 :
    @LT.lt Real Real.instLT ec41470_7091_1_138 ec41470_7091_1_485 :=
  ec41470_7091_1_175 ec41470_7091_1_604 (Nat.add ec41470_7091_1_365 ec41470_7091_1_389) ec41470_7091_1_138 ec41470_7091_1_485 ec41470_7091_1_214 (Nat.mul (nat_lit 256) ec41470_7091_1_249) (ec41470_7091_1_640 ec41470_7091_1_86 ec41470_7091_1_157 (nat_lit 5865) (ec41470_7091_1_634 (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec41470_7091_1_937)) (ec41470_7091_1_642 ec41470_7091_1_470 ec41470_7091_1_249 (nat_lit 256) (ec41470_7091_1_632 ec41470_7091_1_59 ec41470_7091_1_470 ec41470_7091_1_318 ec41470_7091_1_638)) (nat_lit 0) ((by decide +kernel)) ec41470_7091_1_1178

private theorem ec41470_7091_1_1188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_497 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_666) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_666 (ec41470_7091_1_497 p) (ec41470_7091_1_1086 p r) (ec41470_7091_1_1140 p r)

private theorem ec41470_7091_1_1189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_666 (ec41470_7091_1_1086 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_666 (ec41470_7091_1_497 p) (ec41470_7091_1_1086 p r) (ec41470_7091_1_1140 p r)

private theorem ec41470_7091_1_1190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_497 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_666) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_666 (ec41470_7091_1_497 p) (ec41470_7091_1_1086 p r) (ec41470_7091_1_1140 p r)

private theorem ec41470_7091_1_1191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_381 ec41470_7091_1_702) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_1172 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_7091_1_529 p) (ec41470_7091_1_330 p) Bool.false (nat_lit 512) (nat_lit 1) (ec41470_7091_1_522 p) ((by decide +kernel))).1 ((ec41470_7091_1_282 p).1 (ec41470_7091_1_1066 p)))

private theorem ec41470_7091_1_1192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.mul (Nat.succ (nat_lit 18580)) ec41470_7091_1_611) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_984 p ec41470_7091_1_611 Bool.true (nat_lit 18580) (ec41470_7091_1_1184 p)

private theorem ec41470_7091_1_1193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_7091_1_609) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_988 p r ec41470_7091_1_609 Bool.false (nat_lit 3199) (ec41470_7091_1_1185 p r)

private theorem ec41470_7091_1_1194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (Nat.add ec41470_7091_1_1160 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) ec41470_7091_1_1160 s → @LE.le Real Real.instLE x y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_1160

private theorem ec41470_7091_1_1195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1122 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1136 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1122 ec41470_7091_1_1136) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_1122 ec41470_7091_1_1136

private theorem ec41470_7091_1_1196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1122 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1136 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1122 ec41470_7091_1_1136) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1195 p r Bool.true

private theorem ec41470_7091_1_1197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1122 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1136 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1122 ec41470_7091_1_1136) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1196 p r Bool.true

private theorem ec41470_7091_1_1198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_325 p) kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (Nat.add ec41470_7091_1_1160 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) ec41470_7091_1_1160 s → @LE.le Real Real.instLE (ec41470_7091_1_325 p) y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1194 p r (ec41470_7091_1_325 p)

private theorem ec41470_7091_1_1199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_325 p) kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1_8 p r))) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (Nat.add ec41470_7091_1_1160 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) ec41470_7091_1_1160 s → @LE.le Real Real.instLE (ec41470_7091_1_325 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1_8 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1198 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1_8 p r))

private theorem ec41470_7091_1_1200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_7091_1_133 ec41470_7091_1_337 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_404 ec41470_7091_1_451) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_992 p r ec41470_7091_1_133 ec41470_7091_1_337 ec41470_7091_1_404 ec41470_7091_1_451 (ec41470_7091_1_995 p r ec41470_7091_1_86 ec41470_7091_1_383 (nat_lit 69) (ec41470_7091_1_981 p r (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 90886812)) (ec41470_7091_1_1138 p r))) (ec41470_7091_1_1004 p r (nat_lit 100) (ec41470_7091_1_1133 p r))

private theorem ec41470_7091_1_1201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_404 ec41470_7091_1_451) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1200 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_7091_1_1202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_325 p) ec41470_7091_1_787 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1_8 p r))) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (Nat.add ec41470_7091_1_1160 (Nat.mul (Nat.succ n) (Nat.add ky ec41470_7091_1_787)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) ec41470_7091_1_1160 s → @LE.le Real Real.instLE (ec41470_7091_1_325 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1_8 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1199 p r ec41470_7091_1_787

private theorem ec41470_7091_1_1203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_325 p) ec41470_7091_1_787 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1_8 p r))) (Nat.mul (nat_lit 256) ec41470_7091_1_767) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (Nat.add ec41470_7091_1_1160 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec41470_7091_1_767) ec41470_7091_1_787)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) ec41470_7091_1_1160 s → @LE.le Real Real.instLE (ec41470_7091_1_325 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1_8 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1202 p r (Nat.mul (nat_lit 256) ec41470_7091_1_767)

private theorem ec41470_7091_1_1204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_7091_1_762) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_984 p ec41470_7091_1_762 Bool.false (nat_lit 3199) (ec41470_7091_1_1191 p)

private theorem ec41470_7091_1_1205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.mul (Nat.succ (nat_lit 91086)) ec41470_7091_1_603) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_988 p r ec41470_7091_1_603 Bool.true (nat_lit 91086) (ec41470_7091_1_1201 p r)

private theorem ec41470_7091_1_1206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) ec41470_7091_1_729 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_619 ec41470_7091_1_729) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_987 p r ec41470_7091_1_619 ec41470_7091_1_729 Bool.false Bool.true (ec41470_7091_1_1193 p r)

private theorem ec41470_7091_1_1207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_649 p) (Nat.add ec41470_7091_1_199 ec41470_7091_1_271) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_7091_1_649 p) ec41470_7091_1_138 ec41470_7091_1_485 ec41470_7091_1_199 ec41470_7091_1_271 (ec41470_7091_1_653 p ec41470_7091_1_86 ec41470_7091_1_172 (nat_lit 5865) (ec41470_7091_1_646 p (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec41470_7091_1_944 p))) (ec41470_7091_1_654 p ec41470_7091_1_470 ec41470_7091_1_241 (nat_lit 256) (ec41470_7091_1_645 p ec41470_7091_1_59 ec41470_7091_1_470 (ec41470_7091_1_343 p) (ec41470_7091_1_647 p))) ec41470_7091_1_1187

private theorem ec41470_7091_1_1208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_649 p) ec41470_7091_1_391 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_649 p) (Nat.add ec41470_7091_1_380 ec41470_7091_1_391) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_7091_1_649 p) ec41470_7091_1_380 ec41470_7091_1_391 Bool.true Bool.false (ec41470_7091_1_1207 p)

private theorem ec41470_7091_1_1209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_709 ec41470_7091_1_792) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_987 p r ec41470_7091_1_709 ec41470_7091_1_792 Bool.false Bool.false (ec41470_7091_1_988 p r ec41470_7091_1_699 Bool.false (nat_lit 275199) (ec41470_7091_1_989 p r ec41470_7091_1_45 ec41470_7091_1_470 ec41470_7091_1_513 ec41470_7091_1_521 (ec41470_7091_1_981 p r ec41470_7091_1_304 ec41470_7091_1_45 (ec41470_7091_1_884 p r) (ec41470_7091_1_1077 p r)) (ec41470_7091_1_975 p r ec41470_7091_1_320 ec41470_7091_1_470 (ec41470_7091_1_906 p r) (ec41470_7091_1_1050 p r)) ec41470_7091_1_621)) (ec41470_7091_1_988 p r ec41470_7091_1_788 Bool.false (nat_lit 275199) (ec41470_7091_1_989 p r ec41470_7091_1_192 ec41470_7091_1_45 ec41470_7091_1_700 ec41470_7091_1_510 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_7091_1_985 p r) ec41470_7091_1_83 ec41470_7091_1_41 ec41470_7091_1_502 ec41470_7091_1_532 (ec41470_7091_1_995 p r ec41470_7091_1_37 ec41470_7091_1_495 (nat_lit 10) (ec41470_7091_1_981 p r ec41470_7091_1_278 ec41470_7091_1_37 (ec41470_7091_1_850 p r) (ec41470_7091_1_1110 p r))) (ec41470_7091_1_981 p r ec41470_7091_1_339 ec41470_7091_1_41 (ec41470_7091_1_948 p r) (ec41470_7091_1_978 p r))) (ec41470_7091_1_975 p r ec41470_7091_1_304 ec41470_7091_1_45 (ec41470_7091_1_884 p r) (ec41470_7091_1_1077 p r)) ec41470_7091_1_228))

private theorem ec41470_7091_1_1210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_357 p)) (ec41470_7091_1_377 ec41470_7091_1_75) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20752756) ec41470_7091_1_362 (Nat.add (Nat.add ec41470_7091_1_1001 ec41470_7091_1_1024) (Nat.mul (Nat.succ n) (Nat.add (ec41470_7091_1_377 ec41470_7091_1_75) (Nat.add ec41470_7091_1_379 ec41470_7091_1_440))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p)) (Nat.add ec41470_7091_1_1001 ec41470_7091_1_1024) Bool.true → @LT.lt Real Real.instLT (ec41470_7091_1_637 p) (ec41470_7091_1_357 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p) (Nat.add ec41470_7091_1_1001 ec41470_7091_1_1024) (ec41470_7091_1_637 p) (ec41470_7091_1_357 p) (Nat.add ec41470_7091_1_379 ec41470_7091_1_440) (ec41470_7091_1_377 ec41470_7091_1_75) (ec41470_7091_1_1186 p)

private theorem ec41470_7091_1_1211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_723 ec41470_7091_1_677) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_987 p r ec41470_7091_1_723 ec41470_7091_1_677 Bool.false Bool.false (ec41470_7091_1_988 p r ec41470_7091_1_706 Bool.false (nat_lit 275199) (ec41470_7091_1_989 p r ec41470_7091_1_98 ec41470_7091_1_41 ec41470_7091_1_514 ec41470_7091_1_538 (ec41470_7091_1_995 p r ec41470_7091_1_38 ec41470_7091_1_503 (nat_lit 10) (ec41470_7091_1_981 p r ec41470_7091_1_298 ec41470_7091_1_38 (ec41470_7091_1_866 p r) (ec41470_7091_1_1085 p r))) (ec41470_7091_1_975 p r ec41470_7091_1_339 ec41470_7091_1_41 (ec41470_7091_1_948 p r) (ec41470_7091_1_978 p r)) ec41470_7091_1_131)) (ec41470_7091_1_988 p r ec41470_7091_1_668 Bool.false (nat_lit 275199) (ec41470_7091_1_993 p r ec41470_7091_1_470 (ec41470_7091_1_106 p) ec41470_7091_1_525 ec41470_7091_1_449 (ec41470_7091_1_981 p r ec41470_7091_1_320 ec41470_7091_1_470 (ec41470_7091_1_906 p r) (ec41470_7091_1_1050 p r)) (ec41470_7091_1_1126 p r) (ec41470_7091_1_1065 p)))

private theorem ec41470_7091_1_1212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_7091_1_355 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_74 p r) ec41470_7091_1_333) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_479 ec41470_7091_1_627) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_993 p r (ec41470_7091_1_355 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_74 p r) ec41470_7091_1_333) ec41470_7091_1_479 ec41470_7091_1_627 (ec41470_7091_1_981 p r ec41470_7091_1_237 (ec41470_7091_1_355 p) (ec41470_7091_1_828 p r) (ec41470_7091_1_1113 p r)) (ec41470_7091_1_1163 p r)

private theorem ec41470_7091_1_1213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) ec41470_7091_1_865 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_844 ec41470_7091_1_865) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_987 p r ec41470_7091_1_844 ec41470_7091_1_865 Bool.false Bool.false (ec41470_7091_1_1211 p r)

private theorem ec41470_7091_1_1214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_456 p)) ec41470_7091_1_838 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_497 p) (ec41470_7091_1_456 p))) (Nat.add ec41470_7091_1_834 ec41470_7091_1_838) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1097 p r (ec41470_7091_1_497 p) (ec41470_7091_1_456 p) ec41470_7091_1_834 ec41470_7091_1_838 (ec41470_7091_1_1188 p r)

private theorem ec41470_7091_1_1215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_649 p) (Nat.add ec41470_7091_1_380 ec41470_7091_1_391) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_1208 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_7091_1_649 p) ec41470_7091_1_368 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_7091_1_649 p) ec41470_7091_1_470 (ec41470_7091_1_106 p) ec41470_7091_1_249 ec41470_7091_1_207 (ec41470_7091_1_646 p ec41470_7091_1_59 ec41470_7091_1_470 (ec41470_7091_1_343 p) (ec41470_7091_1_647 p)) (ec41470_7091_1_645 p ec41470_7091_1_15 (ec41470_7091_1_106 p) ec41470_7091_1_204 (ec41470_7091_1_864 p)) (ec41470_7091_1_1065 p)))

private theorem ec41470_7091_1_1216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_539 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_357 p) ec41470_7091_1_37) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_396 ec41470_7091_1_628) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_994 p r (ec41470_7091_1_539 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_357 p) ec41470_7091_1_37) ec41470_7091_1_396 ec41470_7091_1_628 (ec41470_7091_1_981 p r ec41470_7091_1_20 (ec41470_7091_1_539 p) ec41470_7091_1_211 (ec41470_7091_1_1135 p r)) (ec41470_7091_1_1148 p r)

private theorem ec41470_7091_1_1217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_7091_1_138 (ec41470_7091_1_156 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_175 (ec41470_7091_1_613 p) (Nat.add ec41470_7091_1_380 ec41470_7091_1_391) ec41470_7091_1_138 (ec41470_7091_1_156 p) ec41470_7091_1_214 (Nat.mul (nat_lit 256) ec41470_7091_1_194) (ec41470_7091_1_654 p ec41470_7091_1_86 ec41470_7091_1_157 (nat_lit 5865) (ec41470_7091_1_645 p (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec41470_7091_1_944 p))) (ec41470_7091_1_653 p (ec41470_7091_1_106 p) ec41470_7091_1_194 (nat_lit 256) (ec41470_7091_1_646 p ec41470_7091_1_15 (ec41470_7091_1_106 p) ec41470_7091_1_204 (ec41470_7091_1_864 p))) (nat_lit 0) ((by decide +kernel)) (ec41470_7091_1_1215 p)

private theorem ec41470_7091_1_1218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_657) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_657 (ec41470_7091_1_669 p) (ec41470_7091_1_1083 p r) (ec41470_7091_1_1189 p r)

private theorem ec41470_7091_1_1219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_669 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_657) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_657 (ec41470_7091_1_669 p) (ec41470_7091_1_1083 p r) (ec41470_7091_1_1189 p r)

private theorem ec41470_7091_1_1220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_657 (ec41470_7091_1_1083 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_657 (ec41470_7091_1_669 p) (ec41470_7091_1_1083 p r) (ec41470_7091_1_1189 p r)

private theorem ec41470_7091_1_1221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_594 p) (Nat.add ec41470_7091_1_213 ec41470_7091_1_240) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_7091_1_594 p) ec41470_7091_1_138 (ec41470_7091_1_156 p) ec41470_7091_1_213 ec41470_7091_1_240 (ec41470_7091_1_601 p ec41470_7091_1_86 ec41470_7091_1_168 (nat_lit 5865) (ec41470_7091_1_596 p (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec41470_7091_1_901 p))) (ec41470_7091_1_600 p (ec41470_7091_1_106 p) ec41470_7091_1_201 (nat_lit 256) (ec41470_7091_1_597 p ec41470_7091_1_12 (ec41470_7091_1_106 p) ec41470_7091_1_188 (ec41470_7091_1_842 p))) (ec41470_7091_1_1217 p)

private theorem ec41470_7091_1_1222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_594 p) (Nat.mul (Nat.succ (nat_lit 299)) ec41470_7091_1_361) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_599 p ec41470_7091_1_361 Bool.true (nat_lit 299) (ec41470_7091_1_1221 p)

private theorem ec41470_7091_1_1223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_594 p) ec41470_7091_1_408 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_594 p) (Nat.add ec41470_7091_1_388 ec41470_7091_1_408) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_7091_1_594 p) ec41470_7091_1_388 ec41470_7091_1_408 Bool.true Bool.false (ec41470_7091_1_1222 p)

private theorem ec41470_7091_1_1224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_396 ec41470_7091_1_628) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1216 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_7091_1_531 p) (ec41470_7091_1_329 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_7091_1_310 (ec41470_7091_1_329 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 (ec41470_7091_1_1069 p))

private theorem ec41470_7091_1_1225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_694 ec41470_7091_1_635) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_980 p ec41470_7091_1_694 ec41470_7091_1_635 Bool.false Bool.false (ec41470_7091_1_984 p ec41470_7091_1_680 Bool.false (nat_lit 3199) (ec41470_7091_1_986 p (ec41470_7091_1_353 p) (ec41470_7091_1_169 p) ec41470_7091_1_536 ec41470_7091_1_462 (ec41470_7091_1_971 p ec41470_7091_1_346 (ec41470_7091_1_353 p) (ec41470_7091_1_942 p) (ec41470_7091_1_970 p)) (ec41470_7091_1_974 p (ec41470_7091_1_106 p) ec41470_7091_1_448 (nat_lit 196) (ec41470_7091_1_1124 p)) (ec41470_7091_1_287 p))) (ec41470_7091_1_1159 p)

private theorem ec41470_7091_1_1226 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_7091_1_733) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_988 p r ec41470_7091_1_733 Bool.false (nat_lit 3199) (ec41470_7091_1_1224 p r)

private theorem ec41470_7091_1_1227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_594 p) (Nat.add ec41470_7091_1_388 ec41470_7091_1_408) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_1223 p (ec41470_7091_1_599 p ec41470_7091_1_382 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_7091_1_594 p) (ec41470_7091_1_166 p) (ec41470_7091_1_355 p) ec41470_7091_1_254 ec41470_7091_1_238 (ec41470_7091_1_601 p (ec41470_7091_1_106 p) ec41470_7091_1_210 (nat_lit 300) (ec41470_7091_1_596 p ec41470_7091_1_12 (ec41470_7091_1_106 p) ec41470_7091_1_188 (ec41470_7091_1_842 p))) (ec41470_7091_1_597 p ec41470_7091_1_57 (ec41470_7091_1_355 p) (ec41470_7091_1_332 p) (ec41470_7091_1_593 p)) (ec41470_7091_1_286 p)))

private theorem ec41470_7091_1_1228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) ec41470_7091_1_754 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_739 ec41470_7091_1_754) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_987 p r ec41470_7091_1_739 ec41470_7091_1_754 Bool.false Bool.false (ec41470_7091_1_1226 p r)

private theorem ec41470_7091_1_1229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_7091_1_126 (ec41470_7091_1_372 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec41470_7091_1_124 (ec41470_7091_1_550 p) (Nat.add ec41470_7091_1_388 ec41470_7091_1_408) ec41470_7091_1_126 (ec41470_7091_1_372 p) (Nat.mul (nat_lit 439875) ec41470_7091_1_149) (Nat.mul (nat_lit 64) ec41470_7091_1_259) (ec41470_7091_1_600 p ec41470_7091_1_86 ec41470_7091_1_149 (nat_lit 439875) (ec41470_7091_1_597 p (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec41470_7091_1_901 p))) (ec41470_7091_1_601 p (ec41470_7091_1_355 p) ec41470_7091_1_259 (nat_lit 64) (ec41470_7091_1_596 p ec41470_7091_1_57 (ec41470_7091_1_355 p) (ec41470_7091_1_332 p) (ec41470_7091_1_593 p))) (nat_lit 3) ((by decide +kernel)) (ec41470_7091_1_1227 p)

private theorem ec41470_7091_1_1230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20752756) ec41470_7091_1_362 (Nat.add (Nat.add ec41470_7091_1_1001 ec41470_7091_1_1024) (Nat.mul (Nat.succ n) (Nat.add (ec41470_7091_1_377 ec41470_7091_1_75) (Nat.add ec41470_7091_1_379 ec41470_7091_1_440))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p)) (Nat.add ec41470_7091_1_1001 ec41470_7091_1_1024) Bool.true → @LT.lt Real Real.instLT (ec41470_7091_1_637 p) (ec41470_7091_1_357 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_1210 p (ec41470_7091_1_971 p ec41470_7091_1_75 (ec41470_7091_1_357 p) (ec41470_7091_1_606 p) (ec41470_7091_1_1129 p))

private theorem ec41470_7091_1_1231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20752756) ec41470_7091_1_362 (Nat.add (Nat.add ec41470_7091_1_1001 ec41470_7091_1_1024) (Nat.mul (Nat.succ (nat_lit 3199)) (Nat.add (ec41470_7091_1_377 ec41470_7091_1_75) (Nat.add ec41470_7091_1_379 ec41470_7091_1_440))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p)) (Nat.add ec41470_7091_1_1001 ec41470_7091_1_1024) Bool.true → @LT.lt Real Real.instLT (ec41470_7091_1_637 p) (ec41470_7091_1_357 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_1230 p (nat_lit 3199)

private theorem ec41470_7091_1_1232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1_362 (ec41470_7091_1_954 p)) (Nat.add ec41470_7091_1_1001 ec41470_7091_1_1024) Bool.true → @LT.lt Real Real.instLT (ec41470_7091_1_637 p) (ec41470_7091_1_357 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_1231 p ((by decide +kernel))

private theorem ec41470_7091_1_1233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_780 ec41470_7091_1_678) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_1177 p (ec41470_7091_1_984 p ec41470_7091_1_667 Bool.false (nat_lit 3199) (ec41470_7091_1_986 p ec41470_7091_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) ec41470_7091_1_37) ec41470_7091_1_499 ec41470_7091_1_472 (ec41470_7091_1_971 p ec41470_7091_1_296 ec41470_7091_1_39 (ec41470_7091_1_851 p) (ec41470_7091_1_1084 p)) (ec41470_7091_1_974 p ec41470_7091_1_37 ec41470_7091_1_457 (nat_lit 9) (ec41470_7091_1_1119 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 512) (nat_lit 9) (nat_lit 2) ((by decide +kernel)))))

private theorem ec41470_7091_1_1234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_658 ec41470_7091_1_652) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1162 p r (ec41470_7091_1_1147 p r)

private theorem ec41470_7091_1_1235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_708 p) (Nat.add ec41470_7091_1_255 ec41470_7091_1_306) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_720 p ec41470_7091_1_126 (ec41470_7091_1_372 p) ec41470_7091_1_255 ec41470_7091_1_306 (ec41470_7091_1_714 p ec41470_7091_1_86 ec41470_7091_1_205 (nat_lit 439875) (ec41470_7091_1_713 p (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec41470_7091_1_1017 p))) (ec41470_7091_1_715 p (ec41470_7091_1_355 p) ec41470_7091_1_289 (nat_lit 64) (ec41470_7091_1_711 p ec41470_7091_1_109 (ec41470_7091_1_355 p) ec41470_7091_1_544 (ec41470_7091_1_712 p))) (ec41470_7091_1_1229 p)

private theorem ec41470_7091_1_1236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_394 p r) ec41470_7091_1_691 → @LT.lt Real Real.instLT (ec41470_7091_1_669 p) (ec41470_7091_1_394 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_832 ec41470_7091_1_691) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1101 p r (ec41470_7091_1_669 p) (ec41470_7091_1_394 p r) ec41470_7091_1_832 ec41470_7091_1_691 (ec41470_7091_1_1219 p r)

private theorem ec41470_7091_1_1237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_708 p) (Nat.mul (Nat.succ (nat_lit 9)) ec41470_7091_1_431) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_717 p ec41470_7091_1_431 Bool.true (nat_lit 9) (ec41470_7091_1_1235 p)

private theorem ec41470_7091_1_1238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_434 ec41470_7091_1_620) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_980 p ec41470_7091_1_434 ec41470_7091_1_620 Bool.true Bool.true (ec41470_7091_1_984 p ec41470_7091_1_411 Bool.true (nat_lit 1282088) (ec41470_7091_1_972 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7091_1_86 (nat_lit 0) ec41470_7091_1_397 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_7091_1_968 p)) (ec41470_7091_1_969 p ec41470_7091_1_1 ec41470_7091_1_86 (ec41470_7091_1_552 p) (ec41470_7091_1_1134 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec41470_7091_1_1192 p)

private theorem ec41470_7091_1_1239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_708 p) ec41470_7091_1_285 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_708 p) (Nat.add ec41470_7091_1_455 ec41470_7091_1_285) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_721 p ec41470_7091_1_455 ec41470_7091_1_285 Bool.true Bool.true (ec41470_7091_1_1237 p)

private theorem ec41470_7091_1_1240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_420 ec41470_7091_1_614) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_987 p r ec41470_7091_1_420 ec41470_7091_1_614 Bool.true Bool.true (ec41470_7091_1_988 p r ec41470_7091_1_400 Bool.true (nat_lit 6285002) (ec41470_7091_1_992 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7091_1_86 (nat_lit 0) ec41470_7091_1_385 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_7091_1_985 p r)) (ec41470_7091_1_975 p r (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 90886812)) (ec41470_7091_1_1138 p r)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec41470_7091_1_1205 p r)

private theorem ec41470_7091_1_1241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_708 p) (Nat.add ec41470_7091_1_455 ec41470_7091_1_285) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_1239 p (ec41470_7091_1_717 p ec41470_7091_1_239 Bool.true (nat_lit 4370077) (ec41470_7091_1_720 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7091_1_86 (nat_lit 0) ec41470_7091_1_226 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_7091_1_708 p)) (ec41470_7091_1_1027 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec41470_7091_1_1242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_106 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_648) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_648 (ec41470_7091_1_106 p) (ec41470_7091_1_1082 p r) (ec41470_7091_1_1220 p r)

private theorem ec41470_7091_1_1243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_106 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_648) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_648 (ec41470_7091_1_106 p) (ec41470_7091_1_1082 p r) (ec41470_7091_1_1220 p r)

private theorem ec41470_7091_1_1244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_648 (ec41470_7091_1_1082 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_648 (ec41470_7091_1_106 p) (ec41470_7091_1_1082 p r) (ec41470_7091_1_1220 p r)

private theorem ec41470_7091_1_1245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_672 ec41470_7091_1_768) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_1152 p (ec41470_7091_1_1204 p)

private theorem ec41470_7091_1_1246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_497 p) (ec41470_7091_1_456 p))) (Nat.add ec41470_7091_1_834 ec41470_7091_1_838) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1214 p r (ec41470_7091_1_1093 p r ec41470_7091_1_670 (ec41470_7091_1_456 p) (ec41470_7091_1_1089 p r) (ec41470_7091_1_1095 p r))

private theorem ec41470_7091_1_1247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_671 ec41470_7091_1_879) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1161 p r (ec41470_7091_1_1209 p r)

private theorem ec41470_7091_1_1248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 196) (ec41470_7091_1_106 p))) (Nat.mul (nat_lit 196) ec41470_7091_1_827) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1103 p r (ec41470_7091_1_106 p) ec41470_7091_1_827 (nat_lit 196) (ec41470_7091_1_1242 p r)

private theorem ec41470_7091_1_1249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_7091_1_106 p)) (Nat.mul (nat_lit 3) ec41470_7091_1_825) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1104 p r (ec41470_7091_1_106 p) ec41470_7091_1_825 (nat_lit 3) (ec41470_7091_1_1243 p r)

private theorem ec41470_7091_1_1250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_708 p) (Nat.add ec41470_7091_1_548 ec41470_7091_1_547) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_721 p ec41470_7091_1_548 ec41470_7091_1_547 Bool.true Bool.true (ec41470_7091_1_721 p ec41470_7091_1_300 ec41470_7091_1_435 Bool.false Bool.true (ec41470_7091_1_717 p ec41470_7091_1_272 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_7091_1_708 p) ec41470_7091_1_137 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7091_1_233 (nat_lit 0) (ec41470_7091_1_713 p ec41470_7091_1_31 ec41470_7091_1_137 ec41470_7091_1_212 (ec41470_7091_1_999 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_7091_1_708 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec41470_7091_1_137 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)))) (ec41470_7091_1_717 p ec41470_7091_1_415 Bool.true (nat_lit 4095) (ec41470_7091_1_720 p ec41470_7091_1_345 ec41470_7091_1_142 ec41470_7091_1_291 ec41470_7091_1_263 (ec41470_7091_1_714 p ec41470_7091_1_319 ec41470_7091_1_270 (nat_lit 10) (ec41470_7091_1_713 p ec41470_7091_1_68 ec41470_7091_1_319 ec41470_7091_1_356 (ec41470_7091_1_908 p))) (ec41470_7091_1_715 p ec41470_7091_1_86 ec41470_7091_1_226 (nat_lit 7) (ec41470_7091_1_1027 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec41470_7091_1_69 ec41470_7091_1_469 (Nat.add ec41470_7091_1_209 ec41470_7091_1_161) ec41470_7091_1_345 ec41470_7091_1_142 (Nat.mul (nat_lit 10) ec41470_7091_1_179) (Nat.mul (nat_lit 7) ec41470_7091_1_108) (ec41470_7091_1_519 ec41470_7091_1_319 ec41470_7091_1_179 (nat_lit 10) (ec41470_7091_1_505 ec41470_7091_1_30 ec41470_7091_1_319 ec41470_7091_1_193 ec41470_7091_1_509)) (ec41470_7091_1_518 ec41470_7091_1_86 ec41470_7091_1_108 (nat_lit 7) (ec41470_7091_1_507 (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec41470_7091_1_766)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_7091_1_504 ec41470_7091_1_337 ec41470_7091_1_145 ec41470_7091_1_209 ec41470_7091_1_161 (ec41470_7091_1_518 ec41470_7091_1_319 ec41470_7091_1_148 (nat_lit 100) (ec41470_7091_1_507 ec41470_7091_1_30 ec41470_7091_1_319 ec41470_7091_1_193 ec41470_7091_1_509)) (ec41470_7091_1_519 ec41470_7091_1_86 ec41470_7091_1_115 (nat_lit 70) (ec41470_7091_1_505 (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec41470_7091_1_766)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))))) (ec41470_7091_1_1241 p)

private theorem ec41470_7091_1_1251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) ec41470_7091_1_998 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_945 ec41470_7091_1_998) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_987 p r ec41470_7091_1_945 ec41470_7091_1_998 Bool.false Bool.false (ec41470_7091_1_1247 p r)

private theorem ec41470_7091_1_1252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_669 p) ec41470_7091_1_831 → @Eq Real (ec41470_7091_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_497 p) (ec41470_7091_1_456 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_951 ec41470_7091_1_831) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1102 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_497 p) (ec41470_7091_1_456 p)) (ec41470_7091_1_669 p) ec41470_7091_1_951 ec41470_7091_1_831 (ec41470_7091_1_1246 p r)

private theorem ec41470_7091_1_1253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_7091_1_421 (ec41470_7091_1_355 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec41470_7091_1_150 (ec41470_7091_1_674 p) (Nat.add ec41470_7091_1_548 ec41470_7091_1_547) ec41470_7091_1_421 (ec41470_7091_1_355 p) (Nat.add ec41470_7091_1_236 ec41470_7091_1_299) (ec41470_7091_1_183 ec41470_7091_1_109) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_7091_1_708 p) ec41470_7091_1_137 ec41470_7091_1_341 ec41470_7091_1_236 ec41470_7091_1_299 (ec41470_7091_1_711 p ec41470_7091_1_31 ec41470_7091_1_137 ec41470_7091_1_212 (ec41470_7091_1_999 p)) (ec41470_7091_1_715 p ec41470_7091_1_319 ec41470_7091_1_268 (nat_lit 64) (ec41470_7091_1_711 p ec41470_7091_1_68 ec41470_7091_1_319 ec41470_7091_1_356 (ec41470_7091_1_908 p)))) (ec41470_7091_1_713 p ec41470_7091_1_109 (ec41470_7091_1_355 p) ec41470_7091_1_544 (ec41470_7091_1_712 p)) (nat_lit 639) ((by decide +kernel)) (ec41470_7091_1_1250 p)

private theorem ec41470_7091_1_1254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_639 (ec41470_7091_1_1081 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_639 (ec41470_7091_1_330 p) (ec41470_7091_1_1081 p r) (ec41470_7091_1_1244 p r)

private theorem ec41470_7091_1_1255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_639) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_639 (ec41470_7091_1_330 p) (ec41470_7091_1_1081 p r) (ec41470_7091_1_1244 p r)

private theorem ec41470_7091_1_1256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_330 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_639) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_639 (ec41470_7091_1_330 p) (ec41470_7091_1_1081 p r) (ec41470_7091_1_1244 p r)

private theorem ec41470_7091_1_1257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_693 ec41470_7091_1_863) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_980 p ec41470_7091_1_693 ec41470_7091_1_863 Bool.false Bool.false (ec41470_7091_1_984 p ec41470_7091_1_683 Bool.false (nat_lit 57599) (ec41470_7091_1_973 p ec41470_7091_1_45 ec41470_7091_1_470 ec41470_7091_1_490 ec41470_7091_1_516 (ec41470_7091_1_971 p ec41470_7091_1_279 ec41470_7091_1_45 (ec41470_7091_1_843 p) (ec41470_7091_1_1109 p)) (ec41470_7091_1_969 p ec41470_7091_1_307 ec41470_7091_1_470 (ec41470_7091_1_867 p) (ec41470_7091_1_1076 p)) ec41470_7091_1_621)) (ec41470_7091_1_1233 p)

private theorem ec41470_7091_1_1258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_353 p) ec41470_7091_1_732 → @Eq Real (ec41470_7091_1_353 p) (ec41470_7091_1_169 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_829 ec41470_7091_1_732) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1102 p r (ec41470_7091_1_169 p) (ec41470_7091_1_353 p) ec41470_7091_1_829 ec41470_7091_1_732 (ec41470_7091_1_1248 p r)

private theorem ec41470_7091_1_1259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) ec41470_7091_1_936 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_940 ec41470_7091_1_936) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_980 p ec41470_7091_1_940 ec41470_7091_1_936 Bool.false Bool.false (ec41470_7091_1_1257 p)

private theorem ec41470_7091_1_1260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_7091_1_325 p) ec41470_7091_1_144 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_7091_1_325 p) ec41470_7091_1_144) (ec41470_7091_1_355 p) ec41470_7091_1_421 (ec41470_7091_1_66 (nat_lit 64) (ec41470_7091_1_325 p) ec41470_7091_1_86 (ec41470_7091_1_1068 p)) (ec41470_7091_1_1253 p)

private theorem ec41470_7091_1_1261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_7091_1_144 (ec41470_7091_1_325 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec41470_7091_1_325 p) ec41470_7091_1_144 (ec41470_7091_1_1260 p)

private theorem ec41470_7091_1_1262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec41470_7091_1_330 p))) (Nat.mul (nat_lit 512) ec41470_7091_1_822) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1103 p r (ec41470_7091_1_330 p) ec41470_7091_1_822 (nat_lit 512) (ec41470_7091_1_1256 p r)

private theorem ec41470_7091_1_1263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) ec41470_7091_1_127 ec41470_7091_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_330 p) ec41470_7091_1_127) (Nat.add ec41470_7091_1_823 ec41470_7091_1_685) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1096 p r (ec41470_7091_1_330 p) ec41470_7091_1_127 ec41470_7091_1_823 ec41470_7091_1_685 (ec41470_7091_1_1255 p r)

private theorem ec41470_7091_1_1264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_625 ec41470_7091_1_833) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_1181 p (ec41470_7091_1_1225 p)

private theorem ec41470_7091_1_1265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_697 ec41470_7091_1_853) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_980 p ec41470_7091_1_697 ec41470_7091_1_853 Bool.false Bool.false (ec41470_7091_1_984 p ec41470_7091_1_688 Bool.false (nat_lit 57599) (ec41470_7091_1_973 p ec41470_7091_1_98 ec41470_7091_1_41 ec41470_7091_1_487 ec41470_7091_1_526 (ec41470_7091_1_977 p ec41470_7091_1_38 ec41470_7091_1_473 (nat_lit 10) (ec41470_7091_1_971 p ec41470_7091_1_258 ec41470_7091_1_38 (ec41470_7091_1_824 p) (ec41470_7091_1_1112 p))) (ec41470_7091_1_969 p ec41470_7091_1_323 ec41470_7091_1_41 (ec41470_7091_1_919 p) (ec41470_7091_1_1049 p)) ec41470_7091_1_131)) (ec41470_7091_1_1245 p)

private theorem ec41470_7091_1_1266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_631) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_631 (ec41470_7091_1_102 p) (ec41470_7091_1_1080 p r) (ec41470_7091_1_1254 p r)

private theorem ec41470_7091_1_1267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_102 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_631) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_631 (ec41470_7091_1_102 p) (ec41470_7091_1_1080 p r) (ec41470_7091_1_1254 p r)

private theorem ec41470_7091_1_1268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_631 (ec41470_7091_1_1080 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_631 (ec41470_7091_1_102 p) (ec41470_7091_1_1080 p r) (ec41470_7091_1_1254 p r)

private theorem ec41470_7091_1_1269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_660 ec41470_7091_1_738) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_1171 p (ec41470_7091_1_1238 p)

private theorem ec41470_7091_1_1270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_624 ec41470_7091_1_818) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1182 p r (ec41470_7091_1_1234 p r)

private theorem ec41470_7091_1_1271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_529 p) ec41470_7091_1_760 → @Eq Real (ec41470_7091_1_529 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec41470_7091_1_330 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_826 ec41470_7091_1_760) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1102 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec41470_7091_1_330 p)) (ec41470_7091_1_529 p) ec41470_7091_1_826 ec41470_7091_1_760 (ec41470_7091_1_1262 p r)

private theorem ec41470_7091_1_1272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) ec41470_7091_1_877 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_846 ec41470_7091_1_877) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_980 p ec41470_7091_1_846 ec41470_7091_1_877 Bool.true Bool.false (ec41470_7091_1_1269 p)

private theorem ec41470_7091_1_1273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_74 p r) ec41470_7091_1_745 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_102 p) (ec41470_7091_1_74 p r)) (Nat.add ec41470_7091_1_816 ec41470_7091_1_745) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1096 p r (ec41470_7091_1_102 p) (ec41470_7091_1_74 p r) ec41470_7091_1_816 ec41470_7091_1_745 (ec41470_7091_1_1266 p r)

private theorem ec41470_7091_1_1274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_619 ec41470_7091_1_729) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1206 p r (ec41470_7091_1_1240 p r)

private theorem ec41470_7091_1_1275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) ec41470_7091_1_870 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_840 ec41470_7091_1_870) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_987 p r ec41470_7091_1_840 ec41470_7091_1_870 Bool.true Bool.false (ec41470_7091_1_1274 p r)

private theorem ec41470_7091_1_1276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_615 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_623) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_623 (ec41470_7091_1_615 p) (ec41470_7091_1_1079 p r) (ec41470_7091_1_1268 p r)

private theorem ec41470_7091_1_1277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_623 (ec41470_7091_1_1079 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_623 (ec41470_7091_1_615 p) (ec41470_7091_1_1079 p r) (ec41470_7091_1_1268 p r)

private theorem ec41470_7091_1_1278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_615 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_623) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_623 (ec41470_7091_1_615 p) (ec41470_7091_1_1079 p r) (ec41470_7091_1_1268 p r)

private theorem ec41470_7091_1_1279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_102 p)) ec41470_7091_1_817 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_615 p) (ec41470_7091_1_102 p))) (Nat.add ec41470_7091_1_815 ec41470_7091_1_817) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1097 p r (ec41470_7091_1_615 p) (ec41470_7091_1_102 p) ec41470_7091_1_815 ec41470_7091_1_817 (ec41470_7091_1_1276 p r)

private theorem ec41470_7091_1_1280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_618 (ec41470_7091_1_1075 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_618 (ec41470_7091_1_659 p) (ec41470_7091_1_1075 p r) (ec41470_7091_1_1277 p r)

private theorem ec41470_7091_1_1281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_659 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_618) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_618 (ec41470_7091_1_659 p) (ec41470_7091_1_1075 p r) (ec41470_7091_1_1277 p r)

private theorem ec41470_7091_1_1282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_659 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_618) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_618 (ec41470_7091_1_659 p) (ec41470_7091_1_1075 p r) (ec41470_7091_1_1277 p r)

private theorem ec41470_7091_1_1283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_123 p) ec41470_7091_1_769 → @Eq Real (ec41470_7091_1_123 p) (ec41470_7091_1_659 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_810 ec41470_7091_1_769) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1102 p r (ec41470_7091_1_659 p) (ec41470_7091_1_123 p) ec41470_7091_1_810 ec41470_7091_1_769 (ec41470_7091_1_1282 p r)

private theorem ec41470_7091_1_1284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_497 p) (ec41470_7091_1_456 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_951 ec41470_7091_1_831) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1252 p r (ec41470_7091_1_1218 p r)

private theorem ec41470_7091_1_1285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_608 (ec41470_7091_1_1072 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_608 (ec41470_7091_1_354 p) (ec41470_7091_1_1072 p r) (ec41470_7091_1_1280 p r)

private theorem ec41470_7091_1_1286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_354 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_608) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_608 (ec41470_7091_1_354 p) (ec41470_7091_1_1072 p r) (ec41470_7091_1_1280 p r)

private theorem ec41470_7091_1_1287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_354 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_608) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_608 (ec41470_7091_1_354 p) (ec41470_7091_1_1072 p r) (ec41470_7091_1_1280 p r)

private theorem ec41470_7091_1_1288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_351 p) ec41470_7091_1_731 → @Eq Real (ec41470_7091_1_354 p) (ec41470_7091_1_351 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_809 ec41470_7091_1_731) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1098 p r (ec41470_7091_1_354 p) (ec41470_7091_1_351 p) ec41470_7091_1_809 ec41470_7091_1_731 (ec41470_7091_1_1287 p r)

private theorem ec41470_7091_1_1289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_43 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_602) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_602 (ec41470_7091_1_43 p) (ec41470_7091_1_1070 p r) (ec41470_7091_1_1285 p r)

private theorem ec41470_7091_1_1290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_43 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_602) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_602 (ec41470_7091_1_43 p) (ec41470_7091_1_1070 p r) (ec41470_7091_1_1285 p r)

private theorem ec41470_7091_1_1291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_602 (ec41470_7091_1_1070 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_602 (ec41470_7091_1_43 p) (ec41470_7091_1_1070 p r) (ec41470_7091_1_1285 p r)

private theorem ec41470_7091_1_1292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_951 ec41470_7091_1_831) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1284 p r ((ec41470_7091_1_656 p).2.2.2.2.2.2.1 (ec41470_7091_1_1139 p))

private theorem ec41470_7091_1_1293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_598 (ec41470_7091_1_1062 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_598 (ec41470_7091_1_563 p) (ec41470_7091_1_1062 p r) (ec41470_7091_1_1291 p r)

private theorem ec41470_7091_1_1294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_563 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_598) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_598 (ec41470_7091_1_563 p) (ec41470_7091_1_1062 p r) (ec41470_7091_1_1291 p r)

private theorem ec41470_7091_1_1295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_563 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_598) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_598 (ec41470_7091_1_563 p) (ec41470_7091_1_1062 p r) (ec41470_7091_1_1291 p r)

private theorem ec41470_7091_1_1296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_1012) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_1012 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1292 p r)

private theorem ec41470_7091_1_1297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_615 p) ec41470_7091_1_814 → @Eq Real (ec41470_7091_1_615 p) (ec41470_7091_1_563 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_802 ec41470_7091_1_814) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1102 p r (ec41470_7091_1_563 p) (ec41470_7091_1_615 p) ec41470_7091_1_802 ec41470_7091_1_814 (ec41470_7091_1_1294 p r)

private theorem ec41470_7091_1_1298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_42 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_592) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_592 (ec41470_7091_1_42 p) (ec41470_7091_1_1060 p r) (ec41470_7091_1_1293 p r)

private theorem ec41470_7091_1_1299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_42 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_592) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_592 (ec41470_7091_1_42 p) (ec41470_7091_1_1060 p r) (ec41470_7091_1_1293 p r)

private theorem ec41470_7091_1_1300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_592 (ec41470_7091_1_1060 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_592 (ec41470_7091_1_42 p) (ec41470_7091_1_1060 p r) (ec41470_7091_1_1293 p r)

private theorem ec41470_7091_1_1301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1007 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1013 ec41470_7091_1_1007) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_1013 ec41470_7091_1_1007 Bool.false Bool.true (ec41470_7091_1_1296 p r)

private theorem ec41470_7091_1_1302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_940 ec41470_7091_1_936) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_1259 p (ec41470_7091_1_1265 p)

private theorem ec41470_7091_1_1303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec41470_7091_1_42 p))) (Nat.mul (nat_lit 1000) ec41470_7091_1_799) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1103 p r (ec41470_7091_1_42 p) ec41470_7091_1_799 (nat_lit 1000) (ec41470_7091_1_1298 p r)

private theorem ec41470_7091_1_1304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_324 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_589) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_589 (ec41470_7091_1_324 p) (ec41470_7091_1_1059 p r) (ec41470_7091_1_1300 p r)

private theorem ec41470_7091_1_1305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_324 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_589) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_589 (ec41470_7091_1_324 p) (ec41470_7091_1_1059 p r) (ec41470_7091_1_1300 p r)

private theorem ec41470_7091_1_1306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_589 (ec41470_7091_1_1059 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_589 (ec41470_7091_1_324 p) (ec41470_7091_1_1059 p r) (ec41470_7091_1_1300 p r)

private theorem ec41470_7091_1_1307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_324 p) ec41470_7091_1_797 → @Eq Real (ec41470_7091_1_324 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec41470_7091_1_42 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_801 ec41470_7091_1_797) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1102 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec41470_7091_1_42 p)) (ec41470_7091_1_324 p) ec41470_7091_1_801 ec41470_7091_1_797 (ec41470_7091_1_1303 p r)

private theorem ec41470_7091_1_1308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_846 ec41470_7091_1_877) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_1272 p (ec41470_7091_1_1264 p)

private theorem ec41470_7091_1_1309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_43 p) ec41470_7091_1_804 → @Eq Real (ec41470_7091_1_43 p) (ec41470_7091_1_324 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_798 ec41470_7091_1_804) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1102 p r (ec41470_7091_1_324 p) (ec41470_7091_1_43 p) ec41470_7091_1_798 ec41470_7091_1_804 (ec41470_7091_1_1305 p r)

private theorem ec41470_7091_1_1310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) ec41470_7091_1_1024 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_1001 ec41470_7091_1_1024) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_980 p ec41470_7091_1_1001 ec41470_7091_1_1024 Bool.true Bool.false (ec41470_7091_1_1308 p)

private theorem ec41470_7091_1_1311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_326 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_578) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_578 (ec41470_7091_1_326 p) (ec41470_7091_1_1055 p r) (ec41470_7091_1_1306 p r)

private theorem ec41470_7091_1_1312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_326 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_578) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_578 (ec41470_7091_1_326 p) (ec41470_7091_1_1055 p r) (ec41470_7091_1_1306 p r)

private theorem ec41470_7091_1_1313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_578 (ec41470_7091_1_1055 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_578 (ec41470_7091_1_326 p) (ec41470_7091_1_1055 p r) (ec41470_7091_1_1306 p r)

private theorem ec41470_7091_1_1314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) ec41470_7091_1_127 ec41470_7091_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_326 p) ec41470_7091_1_127) (Nat.add ec41470_7091_1_794 ec41470_7091_1_685) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1096 p r (ec41470_7091_1_326 p) ec41470_7091_1_127 ec41470_7091_1_794 ec41470_7091_1_685 (ec41470_7091_1_1311 p r)

private theorem ec41470_7091_1_1315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_364 p) ec41470_7091_1_790 → @Eq Real (ec41470_7091_1_364 p) (ec41470_7091_1_326 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_793 ec41470_7091_1_790) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1102 p r (ec41470_7091_1_326 p) (ec41470_7091_1_364 p) ec41470_7091_1_793 ec41470_7091_1_790 (ec41470_7091_1_1312 p r)

private theorem ec41470_7091_1_1316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_555 (ec41470_7091_1_1053 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_555 (ec41470_7091_1_364 p) (ec41470_7091_1_1053 p r) (ec41470_7091_1_1313 p r)

private theorem ec41470_7091_1_1317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_364 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_555) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_555 (ec41470_7091_1_364 p) (ec41470_7091_1_1053 p r) (ec41470_7091_1_1313 p r)

private theorem ec41470_7091_1_1318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_364 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_555) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_555 (ec41470_7091_1_364 p) (ec41470_7091_1_1053 p r) (ec41470_7091_1_1313 p r)

private theorem ec41470_7091_1_1319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_840 ec41470_7091_1_870) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1275 p r (ec41470_7091_1_1270 p r)

private theorem ec41470_7091_1_1320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) ec41470_7091_1_1033 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_985 p r) (Nat.add ec41470_7091_1_997 ec41470_7091_1_1033) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_987 p r ec41470_7091_1_997 ec41470_7091_1_1033 Bool.true Bool.false (ec41470_7091_1_1319 p r)

private theorem ec41470_7091_1_1321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_615 p) (ec41470_7091_1_102 p))) (Nat.add ec41470_7091_1_815 ec41470_7091_1_817) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1279 p r (ec41470_7091_1_1267 p r)

private theorem ec41470_7091_1_1322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_42 p) ec41470_7091_1_800 → @LE.le Real Real.instLE (ec41470_7091_1_364 p) (ec41470_7091_1_42 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_791 ec41470_7091_1_800) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1100 p r (ec41470_7091_1_364 p) (ec41470_7091_1_42 p) ec41470_7091_1_791 ec41470_7091_1_800 (ec41470_7091_1_1318 p r)

private theorem ec41470_7091_1_1323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_325 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_549) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_549 (ec41470_7091_1_325 p) (ec41470_7091_1_1051 p r) (ec41470_7091_1_1316 p r)

private theorem ec41470_7091_1_1324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_325 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_549) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_549 (ec41470_7091_1_325 p) (ec41470_7091_1_1051 p r) (ec41470_7091_1_1316 p r)

private theorem ec41470_7091_1_1325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_549 (ec41470_7091_1_1051 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_549 (ec41470_7091_1_325 p) (ec41470_7091_1_1051 p r) (ec41470_7091_1_1316 p r)

private theorem ec41470_7091_1_1326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_659 p) ec41470_7091_1_811 → @Eq Real (ec41470_7091_1_659 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_615 p) (ec41470_7091_1_102 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_943 ec41470_7091_1_811) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1102 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_615 p) (ec41470_7091_1_102 p)) (ec41470_7091_1_659 p) ec41470_7091_1_943 ec41470_7091_1_811 (ec41470_7091_1_1321 p r)

private theorem ec41470_7091_1_1327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_366 p) ec41470_7091_1_785 → @Eq Real (ec41470_7091_1_366 p) (ec41470_7091_1_325 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_789 ec41470_7091_1_785) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1102 p r (ec41470_7091_1_325 p) (ec41470_7091_1_366 p) ec41470_7091_1_789 ec41470_7091_1_785 (ec41470_7091_1_1324 p r)

private theorem ec41470_7091_1_1328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_366 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_542) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_542 (ec41470_7091_1_366 p) (ec41470_7091_1_1048 p r) (ec41470_7091_1_1325 p r)

private theorem ec41470_7091_1_1329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_542 (ec41470_7091_1_1048 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_542 (ec41470_7091_1_366 p) (ec41470_7091_1_1048 p r) (ec41470_7091_1_1325 p r)

private theorem ec41470_7091_1_1330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_366 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_542) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_542 (ec41470_7091_1_366 p) (ec41470_7091_1_1048 p r) (ec41470_7091_1_1325 p r)

private theorem ec41470_7091_1_1331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_113 p) ec41470_7091_1_725 → @LE.le Real Real.instLE (ec41470_7091_1_366 p) (ec41470_7091_1_113 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_786 ec41470_7091_1_725) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1100 p r (ec41470_7091_1_366 p) (ec41470_7091_1_113 p) ec41470_7091_1_786 ec41470_7091_1_725 (ec41470_7091_1_1328 p r)

private theorem ec41470_7091_1_1332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_64 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_534) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_534 (ec41470_7091_1_64 p) (ec41470_7091_1_1045 p r) (ec41470_7091_1_1329 p r)

private theorem ec41470_7091_1_1333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_534 (ec41470_7091_1_1045 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_534 (ec41470_7091_1_64 p) (ec41470_7091_1_1045 p r) (ec41470_7091_1_1329 p r)

private theorem ec41470_7091_1_1334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_64 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_534) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_534 (ec41470_7091_1_64 p) (ec41470_7091_1_1045 p r) (ec41470_7091_1_1329 p r)

private theorem ec41470_7091_1_1335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_64 p))) ec41470_7091_1_784 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1099 p r (ec41470_7091_1_64 p) ec41470_7091_1_784 (ec41470_7091_1_1334 p r)

private theorem ec41470_7091_1_1336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_106 p) ec41470_7091_1_825 → @Eq Real (ec41470_7091_1_64 p) (ec41470_7091_1_106 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_783 ec41470_7091_1_825) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1098 p r (ec41470_7091_1_64 p) (ec41470_7091_1_106 p) ec41470_7091_1_783 ec41470_7091_1_825 (ec41470_7091_1_1332 p r)

private theorem ec41470_7091_1_1337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_352 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_523) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_523 (ec41470_7091_1_352 p) (ec41470_7091_1_1043 p r) (ec41470_7091_1_1333 p r)

private theorem ec41470_7091_1_1338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_352 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_523) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_523 (ec41470_7091_1_352 p) (ec41470_7091_1_1043 p r) (ec41470_7091_1_1333 p r)

private theorem ec41470_7091_1_1339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_523 (ec41470_7091_1_1043 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_523 (ec41470_7091_1_352 p) (ec41470_7091_1_1043 p r) (ec41470_7091_1_1333 p r)

private theorem ec41470_7091_1_1340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_129 p) ec41470_7091_1_771 → @Eq Real (ec41470_7091_1_129 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_64 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_784 ec41470_7091_1_771) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1102 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_64 p)) (ec41470_7091_1_129 p) ec41470_7091_1_784 ec41470_7091_1_771 (ec41470_7091_1_1335 p r)

private theorem ec41470_7091_1_1341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1_8 p r))) (Nat.mul (nat_lit 256) ec41470_7091_1_767) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (Nat.add ec41470_7091_1_1160 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec41470_7091_1_767) ec41470_7091_1_787)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) ec41470_7091_1_1160 s → @LE.le Real Real.instLE (ec41470_7091_1_325 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1_8 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1203 p r (ec41470_7091_1_1323 p r)

private theorem ec41470_7091_1_1342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_352 p))) ec41470_7091_1_781 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1099 p r (ec41470_7091_1_352 p) ec41470_7091_1_781 (ec41470_7091_1_1338 p r)

private theorem ec41470_7091_1_1343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_7091_1_106 p)) ec41470_7091_1_830 → @Eq Real (ec41470_7091_1_352 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_7091_1_106 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_782 ec41470_7091_1_830) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1098 p r (ec41470_7091_1_352 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_7091_1_106 p)) ec41470_7091_1_782 ec41470_7091_1_830 (ec41470_7091_1_1337 p r)

private theorem ec41470_7091_1_1344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) ec41470_7091_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_517) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_517 ec41470_7091_1_46 (ec41470_7091_1_1042 p r) (ec41470_7091_1_1339 p r)

private theorem ec41470_7091_1_1345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7091_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_517) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_517 ec41470_7091_1_46 (ec41470_7091_1_1042 p r) (ec41470_7091_1_1339 p r)

private theorem ec41470_7091_1_1346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_517 (ec41470_7091_1_1042 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_517 ec41470_7091_1_46 (ec41470_7091_1_1042 p r) (ec41470_7091_1_1339 p r)

private theorem ec41470_7091_1_1347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_387 p) ec41470_7091_1_748 → @Eq Real (ec41470_7091_1_387 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_352 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_781 ec41470_7091_1_748) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1102 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_352 p)) (ec41470_7091_1_387 p) ec41470_7091_1_781 ec41470_7091_1_748 (ec41470_7091_1_1342 p r)

private theorem ec41470_7091_1_1348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec41470_7091_1_37) ec41470_7091_1_759 → @Eq Real ec41470_7091_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec41470_7091_1_37) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_779 ec41470_7091_1_759) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1098 p r ec41470_7091_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec41470_7091_1_37) ec41470_7091_1_779 ec41470_7091_1_759 (ec41470_7091_1_1345 p r)

private theorem ec41470_7091_1_1349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_141 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_498) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_498 (ec41470_7091_1_141 p) (ec41470_7091_1_1039 p r) (ec41470_7091_1_1346 p r)

private theorem ec41470_7091_1_1350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_141 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_498) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_498 (ec41470_7091_1_141 p) (ec41470_7091_1_1039 p r) (ec41470_7091_1_1346 p r)

private theorem ec41470_7091_1_1351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_498 (ec41470_7091_1_1039 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_498 (ec41470_7091_1_141 p) (ec41470_7091_1_1039 p r) (ec41470_7091_1_1346 p r)

private theorem ec41470_7091_1_1352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_615 p) (ec41470_7091_1_563 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_802 ec41470_7091_1_814) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1297 p r (ec41470_7091_1_1278 p r)

private theorem ec41470_7091_1_1353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) ec41470_7091_1_46 ec41470_7091_1_778 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_141 p) ec41470_7091_1_46) (Nat.add ec41470_7091_1_775 ec41470_7091_1_778) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1096 p r (ec41470_7091_1_141 p) ec41470_7091_1_46 ec41470_7091_1_775 ec41470_7091_1_778 (ec41470_7091_1_1350 p r)

private theorem ec41470_7091_1_1354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_354 p) ec41470_7091_1_808 → @Eq Real (ec41470_7091_1_141 p) (ec41470_7091_1_354 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_777 ec41470_7091_1_808) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1098 p r (ec41470_7091_1_141 p) (ec41470_7091_1_354 p) ec41470_7091_1_777 ec41470_7091_1_808 (ec41470_7091_1_1349 p r)

private theorem ec41470_7091_1_1355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_129 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_494) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_494 (ec41470_7091_1_129 p) (ec41470_7091_1_1038 p r) (ec41470_7091_1_1351 p r)

private theorem ec41470_7091_1_1356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_129 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_494) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_494 (ec41470_7091_1_129 p) (ec41470_7091_1_1038 p r) (ec41470_7091_1_1351 p r)

private theorem ec41470_7091_1_1357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_494 (ec41470_7091_1_1038 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_494 (ec41470_7091_1_129 p) (ec41470_7091_1_1038 p r) (ec41470_7091_1_1351 p r)

private theorem ec41470_7091_1_1358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_802 ec41470_7091_1_814) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1352 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_7091_1_605 p) (ec41470_7091_1_551 p) (ec41470_7091_1_1061 p))

private theorem ec41470_7091_1_1359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_321 p) ec41470_7091_1_736 → @Eq Real (ec41470_7091_1_321 p) (ec41470_7091_1_129 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_772 ec41470_7091_1_736) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1102 p r (ec41470_7091_1_129 p) (ec41470_7091_1_321 p) ec41470_7091_1_772 ec41470_7091_1_736 (ec41470_7091_1_1355 p r)

private theorem ec41470_7091_1_1360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_938) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_938 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1358 p r)

private theorem ec41470_7091_1_1361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_123 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_480) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_480 (ec41470_7091_1_123 p) (ec41470_7091_1_1034 p r) (ec41470_7091_1_1357 p r)

private theorem ec41470_7091_1_1362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_480 (ec41470_7091_1_1034 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_480 (ec41470_7091_1_123 p) (ec41470_7091_1_1034 p r) (ec41470_7091_1_1357 p r)

private theorem ec41470_7091_1_1363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_123 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_480) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_480 (ec41470_7091_1_123 p) (ec41470_7091_1_1034 p r) (ec41470_7091_1_1357 p r)

private theorem ec41470_7091_1_1364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_43 p)) ec41470_7091_1_805 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_123 p) (ec41470_7091_1_43 p))) (Nat.add ec41470_7091_1_770 ec41470_7091_1_805) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1097 p r (ec41470_7091_1_123 p) (ec41470_7091_1_43 p) ec41470_7091_1_770 ec41470_7091_1_805 (ec41470_7091_1_1361 p r)

private theorem ec41470_7091_1_1365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_8 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_465) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_465 (ec41470_7091_1_8 p r) (ec41470_7091_1_1030 p r) (ec41470_7091_1_1362 p r)

private theorem ec41470_7091_1_1366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_465 (ec41470_7091_1_1030 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_465 (ec41470_7091_1_8 p r) (ec41470_7091_1_1030 p r) (ec41470_7091_1_1362 p r)

private theorem ec41470_7091_1_1367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_8 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_465) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_465 (ec41470_7091_1_8 p r) (ec41470_7091_1_1030 p r) (ec41470_7091_1_1362 p r)

private theorem ec41470_7091_1_1368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1_8 p r))) (Nat.mul (nat_lit 256) ec41470_7091_1_767) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1103 p r (ec41470_7091_1_8 p r) ec41470_7091_1_767 (nat_lit 256) (ec41470_7091_1_1365 p r)

private theorem ec41470_7091_1_1369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) ec41470_7091_1_127 ec41470_7091_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_8 p r) ec41470_7091_1_127) (Nat.add ec41470_7091_1_765 ec41470_7091_1_685) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1096 p r (ec41470_7091_1_8 p r) ec41470_7091_1_127 ec41470_7091_1_765 ec41470_7091_1_685 (ec41470_7091_1_1367 p r)

private theorem ec41470_7091_1_1370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_329 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_439) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_439 (ec41470_7091_1_329 p) (ec41470_7091_1_1025 p r) (ec41470_7091_1_1366 p r)

private theorem ec41470_7091_1_1371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_439 (ec41470_7091_1_1025 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_439 (ec41470_7091_1_329 p) (ec41470_7091_1_1025 p r) (ec41470_7091_1_1366 p r)

private theorem ec41470_7091_1_1372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_329 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_439) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_439 (ec41470_7091_1_329 p) (ec41470_7091_1_1025 p r) (ec41470_7091_1_1366 p r)

private theorem ec41470_7091_1_1373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_64 p) (ec41470_7091_1_106 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_783 ec41470_7091_1_825) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1336 p r (ec41470_7091_1_1243 p r)

private theorem ec41470_7091_1_1374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_783 ec41470_7091_1_825) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1373 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_7091_1_2 p) (ec41470_7091_1_71 p) (ec41470_7091_1_89 p))

private theorem ec41470_7091_1_1375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_8 p r) ec41470_7091_1_765 → @LE.le Real Real.instLE (ec41470_7091_1_329 p) (ec41470_7091_1_8 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_761 ec41470_7091_1_765) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1100 p r (ec41470_7091_1_329 p) (ec41470_7091_1_8 p r) ec41470_7091_1_761 ec41470_7091_1_765 (ec41470_7091_1_1372 p r)

private theorem ec41470_7091_1_1376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_529 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_427) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_427 (ec41470_7091_1_529 p) (ec41470_7091_1_1019 p r) (ec41470_7091_1_1371 p r)

private theorem ec41470_7091_1_1377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_427 (ec41470_7091_1_1019 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_427 (ec41470_7091_1_529 p) (ec41470_7091_1_1019 p r) (ec41470_7091_1_1371 p r)

private theorem ec41470_7091_1_1378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_529 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_427) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_427 (ec41470_7091_1_529 p) (ec41470_7091_1_1019 p r) (ec41470_7091_1_1371 p r)

private theorem ec41470_7091_1_1379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_931) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_931 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1374 p r)

private theorem ec41470_7091_1_1380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1_529 p))) (Nat.mul (nat_lit 256) ec41470_7091_1_758) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1103 p r (ec41470_7091_1_529 p) ec41470_7091_1_758 (nat_lit 256) (ec41470_7091_1_1378 p r)

private theorem ec41470_7091_1_1381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) ec41470_7091_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_414) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_414 ec41470_7091_1_37 (ec41470_7091_1_1014 p r) (ec41470_7091_1_1377 p r)

private theorem ec41470_7091_1_1382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7091_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_414) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_414 ec41470_7091_1_37 (ec41470_7091_1_1014 p r) (ec41470_7091_1_1377 p r)

private theorem ec41470_7091_1_1383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_414 (ec41470_7091_1_1014 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_414 ec41470_7091_1_37 (ec41470_7091_1_1014 p r) (ec41470_7091_1_1377 p r)

private theorem ec41470_7091_1_1384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_923 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_934 ec41470_7091_1_923) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_934 ec41470_7091_1_923 Bool.false Bool.false (ec41470_7091_1_1379 p r)

private theorem ec41470_7091_1_1385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_352 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_7091_1_106 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_782 ec41470_7091_1_830) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1343 p r (ec41470_7091_1_1249 p r)

private theorem ec41470_7091_1_1386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_782 ec41470_7091_1_830) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1385 p r (ec41470_7091_1_280 p).2.1

private theorem ec41470_7091_1_1387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_329 p) ec41470_7091_1_764 → @LT.lt Real Real.instLT (ec41470_7091_1_541 p) (ec41470_7091_1_329 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_763 ec41470_7091_1_764) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1101 p r (ec41470_7091_1_541 p) (ec41470_7091_1_329 p) ec41470_7091_1_763 ec41470_7091_1_764 (ec41470_7091_1_1380 p r)

private theorem ec41470_7091_1_1388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec41470_7091_1_37) (Nat.mul (nat_lit 3) ec41470_7091_1_757) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1104 p r ec41470_7091_1_37 ec41470_7091_1_757 (nat_lit 3) (ec41470_7091_1_1381 p r)

private theorem ec41470_7091_1_1389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) ec41470_7091_1_319 ec41470_7091_1_703 → @Eq Real ec41470_7091_1_37 ec41470_7091_1_319 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_756 ec41470_7091_1_703) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1098 p r ec41470_7091_1_37 ec41470_7091_1_319 ec41470_7091_1_756 ec41470_7091_1_703 (ec41470_7091_1_1382 p r)

private theorem ec41470_7091_1_1390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_402 (ec41470_7091_1_1009 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_402 (ec41470_7091_1_27 p r) (ec41470_7091_1_1009 p r) (ec41470_7091_1_1383 p r)

private theorem ec41470_7091_1_1391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_27 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_402) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_402 (ec41470_7091_1_27 p r) (ec41470_7091_1_1009 p r) (ec41470_7091_1_1383 p r)

private theorem ec41470_7091_1_1392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_27 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_402) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_402 (ec41470_7091_1_27 p r) (ec41470_7091_1_1009 p r) (ec41470_7091_1_1383 p r)

private theorem ec41470_7091_1_1393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_43 p) (ec41470_7091_1_324 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_798 ec41470_7091_1_804) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1309 p r (ec41470_7091_1_1290 p r)

private theorem ec41470_7091_1_1394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_798 ec41470_7091_1_804) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1393 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec41470_7091_1_314 p) (ec41470_7091_1_36 p))

private theorem ec41470_7091_1_1395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_930) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_930 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1386 p r)

private theorem ec41470_7091_1_1396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_659 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_615 p) (ec41470_7091_1_102 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_943 ec41470_7091_1_811) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1326 p r (ec41470_7091_1_1281 p r)

private theorem ec41470_7091_1_1397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_529 p) ec41470_7091_1_760 → @Eq Real (ec41470_7091_1_27 p r) (ec41470_7091_1_529 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_753 ec41470_7091_1_760) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1098 p r (ec41470_7091_1_27 p r) (ec41470_7091_1_529 p) ec41470_7091_1_753 ec41470_7091_1_760 (ec41470_7091_1_1391 p r)

private theorem ec41470_7091_1_1398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_387 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_386) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_386 (ec41470_7091_1_387 p) (ec41470_7091_1_1002 p r) (ec41470_7091_1_1390 p r)

private theorem ec41470_7091_1_1399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_387 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_386) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_386 (ec41470_7091_1_387 p) (ec41470_7091_1_1002 p r) (ec41470_7091_1_1390 p r)

private theorem ec41470_7091_1_1400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_386 (ec41470_7091_1_1002 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_386 (ec41470_7091_1_387 p) (ec41470_7091_1_1002 p r) (ec41470_7091_1_1390 p r)

private theorem ec41470_7091_1_1401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_928) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_928 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1394 p r)

private theorem ec41470_7091_1_1402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_941 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_935 ec41470_7091_1_941) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_935 ec41470_7091_1_941 Bool.false Bool.false (ec41470_7091_1_1395 p r)

private theorem ec41470_7091_1_1403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_943 ec41470_7091_1_811) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1396 p r ((ec41470_7091_1_629 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_7091_1_1115 p))

private theorem ec41470_7091_1_1404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_358 (ec41470_7091_1_996 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_358 (ec41470_7091_1_74 p r) (ec41470_7091_1_996 p r) (ec41470_7091_1_1400 p r)

private theorem ec41470_7091_1_1405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_74 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_358) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_358 (ec41470_7091_1_74 p r) (ec41470_7091_1_996 p r) (ec41470_7091_1_1400 p r)

private theorem ec41470_7091_1_1406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_74 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_358) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_358 (ec41470_7091_1_74 p r) (ec41470_7091_1_996 p r) (ec41470_7091_1_1400 p r)

private theorem ec41470_7091_1_1407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_920 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_933 ec41470_7091_1_920) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_933 ec41470_7091_1_920 Bool.false Bool.false (ec41470_7091_1_1401 p r)

private theorem ec41470_7091_1_1408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_1005) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_1005 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1403 p r)

private theorem ec41470_7091_1_1409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1_74 p r))) (Nat.mul (nat_lit 65536) ec41470_7091_1_746) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1103 p r (ec41470_7091_1_74 p r) ec41470_7091_1_746 (nat_lit 65536) (ec41470_7091_1_1405 p r)

private theorem ec41470_7091_1_1410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_344) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_344 (ec41470_7091_1_432 p) (ec41470_7091_1_952 p r) (ec41470_7091_1_1404 p r)

private theorem ec41470_7091_1_1411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_432 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_344) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_344 (ec41470_7091_1_432 p) (ec41470_7091_1_952 p r) (ec41470_7091_1_1404 p r)

private theorem ec41470_7091_1_1412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_344 (ec41470_7091_1_952 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_344 (ec41470_7091_1_432 p) (ec41470_7091_1_952 p r) (ec41470_7091_1_1404 p r)

private theorem ec41470_7091_1_1413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_968 p) (Nat.add ec41470_7091_1_1001 ec41470_7091_1_1024) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_1310 p (ec41470_7091_1_1302 p)

private theorem ec41470_7091_1_1414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_324 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec41470_7091_1_42 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_801 ec41470_7091_1_797) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1307 p r (ec41470_7091_1_1304 p r)

private theorem ec41470_7091_1_1415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_801 ec41470_7091_1_797) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1414 p r (ec41470_7091_1_231 p).2.1

private theorem ec41470_7091_1_1416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_8 p r) ec41470_7091_1_127) ec41470_7091_1_858 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1_74 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_8 p r) ec41470_7091_1_127) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_747 ec41470_7091_1_858) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1101 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1_74 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_8 p r) ec41470_7091_1_127) ec41470_7091_1_747 ec41470_7091_1_858 (ec41470_7091_1_1409 p r)

private theorem ec41470_7091_1_1417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_432 p))) ec41470_7091_1_744 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1099 p r (ec41470_7091_1_432 p) ec41470_7091_1_744 (ec41470_7091_1_1410 p r)

private theorem ec41470_7091_1_1418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_284 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_322) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_322 (ec41470_7091_1_284 p) (ec41470_7091_1_932 p r) (ec41470_7091_1_1412 p r)

private theorem ec41470_7091_1_1419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_284 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_322) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_322 (ec41470_7091_1_284 p) (ec41470_7091_1_932 p r) (ec41470_7091_1_1412 p r)

private theorem ec41470_7091_1_1420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_322 (ec41470_7091_1_932 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_322 (ec41470_7091_1_284 p) (ec41470_7091_1_932 p r) (ec41470_7091_1_1412 p r)

private theorem ec41470_7091_1_1421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_141 p) ec41470_7091_1_46) ec41470_7091_1_900 → @Eq Real (ec41470_7091_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_141 p) ec41470_7091_1_46) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_742 ec41470_7091_1_900) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1098 p r (ec41470_7091_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_141 p) ec41470_7091_1_46) ec41470_7091_1_742 ec41470_7091_1_900 (ec41470_7091_1_1411 p r)

private theorem ec41470_7091_1_1422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_927) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_927 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1415 p r)

private theorem ec41470_7091_1_1423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_456 p) ec41470_7091_1_839 → @Eq Real (ec41470_7091_1_456 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_432 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_744 ec41470_7091_1_839) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1102 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_432 p)) (ec41470_7091_1_456 p) ec41470_7091_1_744 ec41470_7091_1_839 (ec41470_7091_1_1417 p r)

private theorem ec41470_7091_1_1424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_309 (ec41470_7091_1_896 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_309 (ec41470_7091_1_321 p) (ec41470_7091_1_896 p r) (ec41470_7091_1_1420 p r)

private theorem ec41470_7091_1_1425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_321 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_309) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_309 (ec41470_7091_1_321 p) (ec41470_7091_1_896 p r) (ec41470_7091_1_1420 p r)

private theorem ec41470_7091_1_1426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_321 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_309) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_309 (ec41470_7091_1_321 p) (ec41470_7091_1_896 p r) (ec41470_7091_1_1420 p r)

private theorem ec41470_7091_1_1427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_7091_1_364 p) (ec41470_7091_1_42 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_791 ec41470_7091_1_800) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1322 p r (ec41470_7091_1_1299 p r)

private theorem ec41470_7091_1_1428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_791 ec41470_7091_1_800) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1427 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_7091_1_336 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_7091_1_33 p) (ec41470_7091_1_348 p))

private theorem ec41470_7091_1_1429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_284 p)) ec41470_7091_1_741 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_321 p) (ec41470_7091_1_284 p))) (Nat.add ec41470_7091_1_737 ec41470_7091_1_741) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1097 p r (ec41470_7091_1_321 p) (ec41470_7091_1_284 p) ec41470_7091_1_737 ec41470_7091_1_741 (ec41470_7091_1_1426 p r)

private theorem ec41470_7091_1_1430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_353 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_290) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_290 (ec41470_7091_1_353 p) (ec41470_7091_1_861 p r) (ec41470_7091_1_1424 p r)

private theorem ec41470_7091_1_1431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_353 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_290) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_290 (ec41470_7091_1_353 p) (ec41470_7091_1_861 p r) (ec41470_7091_1_1424 p r)

private theorem ec41470_7091_1_1432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_290 (ec41470_7091_1_861 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_290 (ec41470_7091_1_353 p) (ec41470_7091_1_861 p r) (ec41470_7091_1_1424 p r)

private theorem ec41470_7091_1_1433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199999)) ec41470_7091_1_925) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_925 Bool.false (nat_lit 2693803488051199999) (ec41470_7091_1_1428 p r)

private theorem ec41470_7091_1_1434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1_353 p))) (Nat.mul (nat_lit 65536) ec41470_7091_1_734) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1103 p r (ec41470_7091_1_353 p) ec41470_7091_1_734 (nat_lit 65536) (ec41470_7091_1_1431 p r)

private theorem ec41470_7091_1_1435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_351 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_266) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_266 (ec41470_7091_1_351 p) (ec41470_7091_1_841 p r) (ec41470_7091_1_1432 p r)

private theorem ec41470_7091_1_1436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_351 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_266) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_266 (ec41470_7091_1_351 p) (ec41470_7091_1_841 p r) (ec41470_7091_1_1432 p r)

private theorem ec41470_7091_1_1437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_266 (ec41470_7091_1_841 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_266 (ec41470_7091_1_351 p) (ec41470_7091_1_841 p r) (ec41470_7091_1_1432 p r)

private theorem ec41470_7091_1_1438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_456 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_432 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_744 ec41470_7091_1_839) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1423 p r (ec41470_7091_1_1091 p r ec41470_7091_1_670 (ec41470_7091_1_456 p) (ec41470_7091_1_1089 p r) (ec41470_7091_1_1095 p r))

private theorem ec41470_7091_1_1439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_744 ec41470_7091_1_839) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1438 p r (ec41470_7091_1_433 p).1

private theorem ec41470_7091_1_1440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_242 (ec41470_7091_1_806 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_242 (ec41470_7091_1_113 p) (ec41470_7091_1_806 p r) (ec41470_7091_1_1437 p r)

private theorem ec41470_7091_1_1441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_113 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_242) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_242 (ec41470_7091_1_113 p) (ec41470_7091_1_806 p r) (ec41470_7091_1_1437 p r)

private theorem ec41470_7091_1_1442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_113 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_242) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_242 (ec41470_7091_1_113 p) (ec41470_7091_1_806 p r) (ec41470_7091_1_1437 p r)

private theorem ec41470_7091_1_1443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_387 p)) ec41470_7091_1_749 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_351 p) (ec41470_7091_1_387 p))) (Nat.add ec41470_7091_1_730 ec41470_7091_1_749) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1097 p r (ec41470_7091_1_351 p) (ec41470_7091_1_387 p) ec41470_7091_1_730 ec41470_7091_1_749 (ec41470_7091_1_1435 p r)

private theorem ec41470_7091_1_1444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_330 p) ec41470_7091_1_127) ec41470_7091_1_890 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1_353 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_330 p) ec41470_7091_1_127) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_735 ec41470_7091_1_890) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1101 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1_353 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_330 p) ec41470_7091_1_127) ec41470_7091_1_735 ec41470_7091_1_890 (ec41470_7091_1_1434 p r)

private theorem ec41470_7091_1_1445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_364 p) (ec41470_7091_1_326 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_793 ec41470_7091_1_790) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1315 p r (ec41470_7091_1_1317 p r)

private theorem ec41470_7091_1_1446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_793 ec41470_7091_1_790) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1445 p r (ec41470_7091_1_340 p).2

private theorem ec41470_7091_1_1447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_141 p) (ec41470_7091_1_354 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_777 ec41470_7091_1_808) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1354 p r (ec41470_7091_1_1286 p r)

private theorem ec41470_7091_1_1448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_777 ec41470_7091_1_808) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1447 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_7091_1_100 p) (ec41470_7091_1_327 p) (ec41470_7091_1_406 p))

private theorem ec41470_7091_1_1449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_912) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_912 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1439 p r)

private theorem ec41470_7091_1_1450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec41470_7091_1_113 p))) (Nat.mul (nat_lit 10000) ec41470_7091_1_726) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1103 p r (ec41470_7091_1_113 p) ec41470_7091_1_726 (nat_lit 10000) (ec41470_7091_1_1442 p r)

private theorem ec41470_7091_1_1451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_350 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_202) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_202 (ec41470_7091_1_350 p) (ec41470_7091_1_752 p r) (ec41470_7091_1_1440 p r)

private theorem ec41470_7091_1_1452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_350 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_202) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_202 (ec41470_7091_1_350 p) (ec41470_7091_1_752 p r) (ec41470_7091_1_1440 p r)

private theorem ec41470_7091_1_1453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_202 (ec41470_7091_1_752 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_202 (ec41470_7091_1_350 p) (ec41470_7091_1_752 p r) (ec41470_7091_1_1440 p r)

private theorem ec41470_7091_1_1454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_529 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec41470_7091_1_330 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_826 ec41470_7091_1_760) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1271 p r (ec41470_7091_1_1376 p r)

private theorem ec41470_7091_1_1455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_826 ec41470_7091_1_760) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1454 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_7091_1_529 p) (ec41470_7091_1_330 p) Bool.false (nat_lit 512) (nat_lit 0) (ec41470_7091_1_522 p))

private theorem ec41470_7091_1_1456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199999)) ec41470_7091_1_921) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_921 Bool.false (nat_lit 2693803488051199999) (ec41470_7091_1_1446 p r)

private theorem ec41470_7091_1_1457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_123 p) (ec41470_7091_1_659 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_810 ec41470_7091_1_769) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1283 p r (ec41470_7091_1_1363 p r)

private theorem ec41470_7091_1_1458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_810 ec41470_7091_1_769) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1457 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_7091_1_51 p) (ec41470_7091_1_655 p) (ec41470_7091_1_80 p))

private theorem ec41470_7091_1_1459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_917) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_917 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1448 p r)

private theorem ec41470_7091_1_1460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_170 (ec41470_7091_1_724 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_170 (ec41470_7091_1_85 p r) (ec41470_7091_1_724 p r) (ec41470_7091_1_1453 p r)

private theorem ec41470_7091_1_1461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_85 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_170) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_170 (ec41470_7091_1_85 p r) (ec41470_7091_1_724 p r) (ec41470_7091_1_1453 p r)

private theorem ec41470_7091_1_1462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_85 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_170) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_170 (ec41470_7091_1_85 p r) (ec41470_7091_1_724 p r) (ec41470_7091_1_1453 p r)

private theorem ec41470_7091_1_1463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1_350 p))) (Nat.mul (nat_lit 65536) ec41470_7091_1_719) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1103 p r (ec41470_7091_1_350 p) ec41470_7091_1_719 (nat_lit 65536) (ec41470_7091_1_1452 p r)

private theorem ec41470_7091_1_1464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_350 p) ec41470_7091_1_718 → @Eq Real (ec41470_7091_1_350 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec41470_7091_1_113 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_728 ec41470_7091_1_718) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1102 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec41470_7091_1_113 p)) (ec41470_7091_1_350 p) ec41470_7091_1_728 ec41470_7091_1_718 (ec41470_7091_1_1450 p r)

private theorem ec41470_7091_1_1465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 1638399)) ec41470_7091_1_918) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_918 Bool.false (nat_lit 1638399) (ec41470_7091_1_1455 p r)

private theorem ec41470_7091_1_1466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_929 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_924 ec41470_7091_1_929) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_924 ec41470_7091_1_929 Bool.false Bool.false (ec41470_7091_1_1456 p r)

private theorem ec41470_7091_1_1467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_915) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_915 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1458 p r)

private theorem ec41470_7091_1_1468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec41470_7091_1_637 p) (ec41470_7091_1_357 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1_1232 p (ec41470_7091_1_1413 p)

private theorem ec41470_7091_1_1469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) ec41470_7091_1_319 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_121 ec41470_7091_1_319 (ec41470_7091_1_612 p r) (ec41470_7091_1_1460 p r)

private theorem ec41470_7091_1_1470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7091_1_319) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_121 ec41470_7091_1_319 (ec41470_7091_1_612 p r) (ec41470_7091_1_1460 p r)

private theorem ec41470_7091_1_1471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_121 (ec41470_7091_1_612 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_121 ec41470_7091_1_319 (ec41470_7091_1_612 p r) (ec41470_7091_1_1460 p r)

private theorem ec41470_7091_1_1472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_27 p r) ec41470_7091_1_751 → @Eq Real (ec41470_7091_1_85 p r) (ec41470_7091_1_27 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_705 ec41470_7091_1_751) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1098 p r (ec41470_7091_1_85 p r) (ec41470_7091_1_27 p r) ec41470_7091_1_705 ec41470_7091_1_751 (ec41470_7091_1_1462 p r)

private theorem ec41470_7091_1_1473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_326 p) ec41470_7091_1_127) ec41470_7091_1_871 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1_350 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_326 p) ec41470_7091_1_127) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_727 ec41470_7091_1_871) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1101 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1_350 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_326 p) ec41470_7091_1_127) ec41470_7091_1_727 ec41470_7091_1_871 (ec41470_7091_1_1463 p r)

private theorem ec41470_7091_1_1474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_7091_1_329 p) (ec41470_7091_1_541 p) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_7091_1_329 p) (ec41470_7091_1_541 p)) (ec41470_7091_1_357 p) (ec41470_7091_1_637 p) (ec41470_7091_1_95 (ec41470_7091_1_329 p) (ec41470_7091_1_529 p) (ec41470_7091_1_1069 p)) (ec41470_7091_1_1468 p)

private theorem ec41470_7091_1_1475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_852 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_922 ec41470_7091_1_852) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_922 ec41470_7091_1_852 Bool.false Bool.false (ec41470_7091_1_1465 p r)

private theorem ec41470_7091_1_1476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec41470_7091_1_541 p) (ec41470_7091_1_329 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec41470_7091_1_329 p) (ec41470_7091_1_541 p) (ec41470_7091_1_1474 p)

private theorem ec41470_7091_1_1477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_293 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_48 (ec41470_7091_1_293 p r) (ec41470_7091_1_506 p r) (ec41470_7091_1_1471 p r)

private theorem ec41470_7091_1_1478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_293 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_48 (ec41470_7091_1_293 p r) (ec41470_7091_1_506 p r) (ec41470_7091_1_1471 p r)

private theorem ec41470_7091_1_1479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_48 (ec41470_7091_1_506 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_48 (ec41470_7091_1_293 p r) (ec41470_7091_1_506 p r) (ec41470_7091_1_1471 p r)

private theorem ec41470_7091_1_1480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_7091_1_319)) (Nat.mul (nat_lit 100) ec41470_7091_1_701) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1103 p r ec41470_7091_1_319 ec41470_7091_1_701 (nat_lit 100) (ec41470_7091_1_1470 p r)

private theorem ec41470_7091_1_1481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_123 p) (ec41470_7091_1_43 p))) (Nat.add ec41470_7091_1_770 ec41470_7091_1_805) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1364 p r (ec41470_7091_1_1289 p r)

private theorem ec41470_7091_1_1482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_394 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 ec41470_7091_1_22) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r ec41470_7091_1_22 (ec41470_7091_1_394 p r) ec41470_7091_1_223 (ec41470_7091_1_1479 p r)

private theorem ec41470_7091_1_1483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r) ec41470_7091_1_22 ec41470_7091_1_223 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1094 p r ec41470_7091_1_22 (ec41470_7091_1_394 p r) ec41470_7091_1_223 (ec41470_7091_1_1479 p r)

private theorem ec41470_7091_1_1484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (ec41470_7091_1_394 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 ec41470_7091_1_22) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r ec41470_7091_1_22 (ec41470_7091_1_394 p r) ec41470_7091_1_223 (ec41470_7091_1_1479 p r)

private theorem ec41470_7091_1_1485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_85 p r) ec41470_7091_1_704 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_293 p r) (ec41470_7091_1_85 p r)) (Nat.add ec41470_7091_1_696 ec41470_7091_1_704) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1096 p r (ec41470_7091_1_293 p r) (ec41470_7091_1_85 p r) ec41470_7091_1_696 ec41470_7091_1_704 (ec41470_7091_1_1478 p r)

private theorem ec41470_7091_1_1486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) ec41470_7091_1_145 ec41470_7091_1_689 → @LT.lt Real Real.instLT ec41470_7091_1_337 ec41470_7091_1_145 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_707 ec41470_7091_1_689) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1101 p r ec41470_7091_1_337 ec41470_7091_1_145 ec41470_7091_1_707 ec41470_7091_1_689 (ec41470_7091_1_1480 p r)

private theorem ec41470_7091_1_1487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_102 p) (ec41470_7091_1_74 p r)) ec41470_7091_1_905 → @Eq Real (ec41470_7091_1_293 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_102 p) (ec41470_7091_1_74 p r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_695 ec41470_7091_1_905) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1098 p r (ec41470_7091_1_293 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_102 p) (ec41470_7091_1_74 p r)) ec41470_7091_1_695 ec41470_7091_1_905 (ec41470_7091_1_1477 p r)

private theorem ec41470_7091_1_1488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_366 p) (ec41470_7091_1_325 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_789 ec41470_7091_1_785) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1327 p r (ec41470_7091_1_1330 p r)

private theorem ec41470_7091_1_1489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_789 ec41470_7091_1_785) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1488 p r (ec41470_7091_1_335 p).2

private theorem ec41470_7091_1_1490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_284 p) ec41470_7091_1_740 → @Eq Real (ec41470_7091_1_284 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_123 p) (ec41470_7091_1_43 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_910 ec41470_7091_1_740) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1102 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_123 p) (ec41470_7091_1_43 p)) (ec41470_7091_1_284 p) ec41470_7091_1_910 ec41470_7091_1_740 (ec41470_7091_1_1481 p r)

private theorem ec41470_7091_1_1491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7091_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1_673 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1093 p r (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 130264343586921752520958159625691335564152064000)) (ec41470_7091_1_1483 p r)

private theorem ec41470_7091_1_1492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) ec41470_7091_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1_673 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1091 p r (nat_lit 1) ec41470_7091_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 130264343586921752520958159625691335564152064000)) (ec41470_7091_1_1483 p r)

private theorem ec41470_7091_1_1493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_293 p r) (ec41470_7091_1_85 p r)) ec41470_7091_1_847 → @Eq Real (ec41470_7091_1_394 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_293 p r) (ec41470_7091_1_85 p r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_690 ec41470_7091_1_847) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1098 p r (ec41470_7091_1_394 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_293 p r) (ec41470_7091_1_85 p r)) ec41470_7091_1_690 ec41470_7091_1_847 (ec41470_7091_1_1482 p r)

private theorem ec41470_7091_1_1494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_102 p) (ec41470_7091_1_74 p r)) (Nat.add ec41470_7091_1_816 ec41470_7091_1_745) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1273 p r (ec41470_7091_1_1406 p r)

private theorem ec41470_7091_1_1495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 1765411053929234431999999999)) ec41470_7091_1_909) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_909 Bool.false (nat_lit 1765411053929234431999999999) (ec41470_7091_1_1489 p r)

private theorem ec41470_7091_1_1496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_7091_1_86) (Nat.mul (nat_lit 1048576) ec41470_7091_1_681) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1108 p r (nat_lit 1048576) (ec41470_7091_1_1492 p r)

private theorem ec41470_7091_1_1497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec41470_7091_1_86)) (Nat.mul (nat_lit 18446744073709551616) ec41470_7091_1_682) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1103 p r ec41470_7091_1_86 ec41470_7091_1_682 (nat_lit 18446744073709551616) (ec41470_7091_1_1491 p r)

private theorem ec41470_7091_1_1498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec41470_7091_1_86) (Nat.mul (nat_lit 70) ec41470_7091_1_681) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1108 p r (nat_lit 70) (ec41470_7091_1_1492 p r)

private theorem ec41470_7091_1_1499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7091_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add (nat_lit 0) ec41470_7091_1_681) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1101 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7091_1_86 (nat_lit 0) ec41470_7091_1_681 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_7091_1_1092 p r)) (ec41470_7091_1_1492 p r)

private theorem ec41470_7091_1_1500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add (nat_lit 0) ec41470_7091_1_681) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1499 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec41470_7091_1_1501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_325 p) ec41470_7091_1_787 → @LT.lt Real Real.instLT ec41470_7091_1_144 (ec41470_7091_1_325 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_686 ec41470_7091_1_787) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1101 p r ec41470_7091_1_144 (ec41470_7091_1_325 p) ec41470_7091_1_686 ec41470_7091_1_787 (ec41470_7091_1_1497 p r)

private theorem ec41470_7091_1_1502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_353 p) (ec41470_7091_1_169 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_829 ec41470_7091_1_732) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1258 p r (ec41470_7091_1_1430 p r)

private theorem ec41470_7091_1_1503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_829 ec41470_7091_1_732) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1502 p r (ec41470_7091_1_287 p)

private theorem ec41470_7091_1_1504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 32566085896730438124940305537612656187990343679)) ec41470_7091_1_687) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_687 Bool.true (nat_lit 32566085896730438124940305537612656187990343679) (ec41470_7091_1_1500 p r)

private theorem ec41470_7091_1_1505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 54975581388799)) ec41470_7091_1_904) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_904 Bool.false (nat_lit 54975581388799) (ec41470_7091_1_1503 p r)

private theorem ec41470_7091_1_1506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_916 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_907 ec41470_7091_1_916) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_907 ec41470_7091_1_916 Bool.false Bool.false (ec41470_7091_1_1505 p r)

private theorem ec41470_7091_1_1507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_7091_1_669 p) (ec41470_7091_1_394 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_832 ec41470_7091_1_691) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1236 p r (ec41470_7091_1_1484 p r)

private theorem ec41470_7091_1_1508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_129 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_64 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_784 ec41470_7091_1_771) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1340 p r (ec41470_7091_1_1356 p r)

private theorem ec41470_7091_1_1509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_784 ec41470_7091_1_771) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1508 p r (ec41470_7091_1_73 p).1

private theorem ec41470_7091_1_1510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_141 p) ec41470_7091_1_46) (Nat.add ec41470_7091_1_775 ec41470_7091_1_778) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1353 p r (ec41470_7091_1_1344 p r)

private theorem ec41470_7091_1_1511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_354 p) (ec41470_7091_1_351 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_809 ec41470_7091_1_731) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1288 p r (ec41470_7091_1_1436 p r)

private theorem ec41470_7091_1_1512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_809 ec41470_7091_1_731) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1511 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_7091_1_327 p) (ec41470_7091_1_328 p) (ec41470_7091_1_125 p))

private theorem ec41470_7091_1_1513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_902) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_902 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1509 p r)

private theorem ec41470_7091_1_1514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_894) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_894 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1512 p r)

private theorem ec41470_7091_1_1515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_330 p) ec41470_7091_1_127) (Nat.add ec41470_7091_1_823 ec41470_7091_1_685) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1263 p r (ec41470_7091_1_1496 p r)

private theorem ec41470_7091_1_1516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1011 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_898 ec41470_7091_1_1011) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_898 ec41470_7091_1_1011 Bool.false Bool.false (ec41470_7091_1_1514 p r)

private theorem ec41470_7091_1_1517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (Nat.add ec41470_7091_1_1160 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec41470_7091_1_767) ec41470_7091_1_787)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) ec41470_7091_1_1160 s → @LE.le Real Real.instLE (ec41470_7091_1_325 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1_8 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1341 p r (ec41470_7091_1_1368 p r)

private theorem ec41470_7091_1_1518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (Nat.add ec41470_7091_1_1160 (Nat.mul (Nat.succ (nat_lit 41264742424)) (Nat.add (Nat.mul (nat_lit 256) ec41470_7091_1_767) ec41470_7091_1_787)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) ec41470_7091_1_1160 s → @LE.le Real Real.instLE (ec41470_7091_1_325 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1_8 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1517 p r (nat_lit 41264742424)

private theorem ec41470_7091_1_1519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) ec41470_7091_1_1160 s → @LE.le Real Real.instLE (ec41470_7091_1_325 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1_8 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1518 p r ((by decide +kernel))

private theorem ec41470_7091_1_1520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 130264343586921752520958159625691335564152064000) ec41470_7091_1_673 (ec41470_7091_1_1090 p r)) ec41470_7091_1_1160 Bool.true → @LE.le Real Real.instLE (ec41470_7091_1_325 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1_8 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1519 p r Bool.true

private theorem ec41470_7091_1_1521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_7091_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec41470_7091_1_37) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_779 ec41470_7091_1_759) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1348 p r (ec41470_7091_1_1388 p r)

private theorem ec41470_7091_1_1522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_779 ec41470_7091_1_759) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1521 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 8) (nat_lit 3) (nat_lit 2) ((by decide +kernel)))

private theorem ec41470_7091_1_1523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_387 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1_352 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_781 ec41470_7091_1_748) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1347 p r (ec41470_7091_1_1398 p r)

private theorem ec41470_7091_1_1524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_781 ec41470_7091_1_748) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1523 p r (ec41470_7091_1_349 p).1

private theorem ec41470_7091_1_1525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_889) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_889 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1522 p r)

private theorem ec41470_7091_1_1526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_7091_1_329 p) (ec41470_7091_1_8 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_761 ec41470_7091_1_765) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1375 p r (ec41470_7091_1_1367 p r)

private theorem ec41470_7091_1_1527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_761 ec41470_7091_1_765) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1526 p r (ec41470_7091_1_40 p r)

private theorem ec41470_7091_1_1528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_886) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_886 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1524 p r)

private theorem ec41470_7091_1_1529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1023 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_893 ec41470_7091_1_1023) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_893 ec41470_7091_1_1023 Bool.false Bool.false (ec41470_7091_1_1525 p r)

private theorem ec41470_7091_1_1530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 10522669881599)) ec41470_7091_1_882) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_882 Bool.false (nat_lit 10522669881599) (ec41470_7091_1_1527 p r)

private theorem ec41470_7091_1_1531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_913 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_887 ec41470_7091_1_913) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_887 ec41470_7091_1_913 Bool.false Bool.false (ec41470_7091_1_1530 p r)

private theorem ec41470_7091_1_1532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_935 ec41470_7091_1_941) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1402 p r (ec41470_7091_1_1360 p r)

private theorem ec41470_7091_1_1533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_7091_1_366 p) (ec41470_7091_1_113 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_786 ec41470_7091_1_725) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1331 p r (ec41470_7091_1_1441 p r)

private theorem ec41470_7091_1_1534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_786 ec41470_7091_1_725) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1533 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_7091_1_334 p) (ec41470_7091_1_67 p) (ec41470_7091_1_32 p) (ec41470_7091_1_347 p))

private theorem ec41470_7091_1_1535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_7091_1_541 p) (ec41470_7091_1_329 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_763 ec41470_7091_1_764) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1387 p r (ec41470_7091_1_1370 p r)

private theorem ec41470_7091_1_1536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 1765411053929234431999999999)) ec41470_7091_1_876) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_876 Bool.false (nat_lit 1765411053929234431999999999) (ec41470_7091_1_1534 p r)

private theorem ec41470_7091_1_1537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_926 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_880 ec41470_7091_1_926) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_880 ec41470_7091_1_926 Bool.false Bool.false (ec41470_7091_1_1536 p r)

private theorem ec41470_7091_1_1538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_27 p r) (ec41470_7091_1_529 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_753 ec41470_7091_1_760) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1397 p r (ec41470_7091_1_1376 p r)

private theorem ec41470_7091_1_1539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_753 ec41470_7091_1_760) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1538 p r (ec41470_7091_1_4 p r).1

private theorem ec41470_7091_1_1540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_326 p) ec41470_7091_1_127) (Nat.add ec41470_7091_1_794 ec41470_7091_1_685) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1314 p r (ec41470_7091_1_1496 p r)

private theorem ec41470_7091_1_1541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_321 p) (ec41470_7091_1_129 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_772 ec41470_7091_1_736) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1359 p r (ec41470_7091_1_1425 p r)

private theorem ec41470_7091_1_1542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_772 ec41470_7091_1_736) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1541 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_7091_1_305 p) (ec41470_7091_1_99 p) (ec41470_7091_1_520 p))

private theorem ec41470_7091_1_1543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_873) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_873 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1539 p r)

private theorem ec41470_7091_1_1544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_872) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_872 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1542 p r)

private theorem ec41470_7091_1_1545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1015 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_878 ec41470_7091_1_1015) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_878 ec41470_7091_1_1015 Bool.false Bool.false (ec41470_7091_1_1543 p r)

private theorem ec41470_7091_1_1546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_888 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_874 ec41470_7091_1_888) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_874 ec41470_7091_1_888 Bool.false Bool.false (ec41470_7091_1_1544 p r)

private theorem ec41470_7091_1_1547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_7091_1_144 (ec41470_7091_1_325 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_686 ec41470_7091_1_787) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1501 p r (ec41470_7091_1_1323 p r)

private theorem ec41470_7091_1_1548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_351 p) (ec41470_7091_1_387 p))) (Nat.add ec41470_7091_1_730 ec41470_7091_1_749) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1443 p r (ec41470_7091_1_1399 p r)

private theorem ec41470_7091_1_1549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_934 ec41470_7091_1_923) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1384 p r (ec41470_7091_1_1459 p r)

private theorem ec41470_7091_1_1550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_563 p) ec41470_7091_1_803 → @Eq Real (ec41470_7091_1_563 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_351 p) (ec41470_7091_1_387 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_862 ec41470_7091_1_803) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1102 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_351 p) (ec41470_7091_1_387 p)) (ec41470_7091_1_563 p) ec41470_7091_1_862 ec41470_7091_1_803 (ec41470_7091_1_1548 p r)

private theorem ec41470_7091_1_1551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_321 p) (ec41470_7091_1_284 p))) (Nat.add ec41470_7091_1_737 ec41470_7091_1_741) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1429 p r (ec41470_7091_1_1418 p r)

private theorem ec41470_7091_1_1552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1036 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1022 ec41470_7091_1_1036) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_1022 ec41470_7091_1_1036 Bool.false Bool.false (ec41470_7091_1_1549 p r)

private theorem ec41470_7091_1_1553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_7091_1_37 ec41470_7091_1_319 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_756 ec41470_7091_1_703) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1389 p r (ec41470_7091_1_1469 p r)

private theorem ec41470_7091_1_1554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_756 ec41470_7091_1_703) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1553 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_7091_1_1555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_85 p r) (ec41470_7091_1_27 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_705 ec41470_7091_1_751) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1472 p r (ec41470_7091_1_1392 p r)

private theorem ec41470_7091_1_1556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_705 ec41470_7091_1_751) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1555 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_7091_1_27 p r)).2

private theorem ec41470_7091_1_1557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_8 p r) ec41470_7091_1_127) (Nat.add ec41470_7091_1_765 ec41470_7091_1_685) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1369 p r (ec41470_7091_1_1496 p r)

private theorem ec41470_7091_1_1558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (ec41470_7091_1_497 p) ec41470_7091_1_835 → @Eq Real (ec41470_7091_1_497 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_321 p) (ec41470_7091_1_284 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_857 ec41470_7091_1_835) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1102 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_321 p) (ec41470_7091_1_284 p)) (ec41470_7091_1_497 p) ec41470_7091_1_857 ec41470_7091_1_835 (ec41470_7091_1_1551 p r)

private theorem ec41470_7091_1_1559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_686 ec41470_7091_1_787) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1547 p r (ec41470_7091_1_1261 p)

private theorem ec41470_7091_1_1560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 8081410464153599)) ec41470_7091_1_855) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_855 Bool.false (nat_lit 8081410464153599) (ec41470_7091_1_1554 p r)

private theorem ec41470_7091_1_1561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_854) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_854 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1556 p r)

private theorem ec41470_7091_1_1562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 1765411053929234390735257574)) ec41470_7091_1_868) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_868 Bool.true (nat_lit 1765411053929234390735257574) (ec41470_7091_1_1559 p r)

private theorem ec41470_7091_1_1563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_903 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_859 ec41470_7091_1_903) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_859 ec41470_7091_1_903 Bool.false Bool.false (ec41470_7091_1_1560 p r)

private theorem ec41470_7091_1_1564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_933 ec41470_7091_1_920) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1407 p r (ec41470_7091_1_1467 p r)

private theorem ec41470_7091_1_1565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1010 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_860 ec41470_7091_1_1010) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_860 ec41470_7091_1_1010 Bool.false Bool.false (ec41470_7091_1_1561 p r)

private theorem ec41470_7091_1_1566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_883 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_869 ec41470_7091_1_883) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_869 ec41470_7091_1_883 Bool.true Bool.true (ec41470_7091_1_1562 p r)

private theorem ec41470_7091_1_1567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_924 ec41470_7091_1_929) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1466 p r (ec41470_7091_1_1422 p r)

private theorem ec41470_7091_1_1568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_497 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_321 p) (ec41470_7091_1_284 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_857 ec41470_7091_1_835) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1558 p r (ec41470_7091_1_1190 p r)

private theorem ec41470_7091_1_1569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1035 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1021 ec41470_7091_1_1035) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_1021 ec41470_7091_1_1035 Bool.false Bool.false (ec41470_7091_1_1567 p r)

private theorem ec41470_7091_1_1570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_857 ec41470_7091_1_835) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1568 p r ((ec41470_7091_1_453 p).2.2.2.2.2.2.1 (ec41470_7091_1_1130 p))

private theorem ec41470_7091_1_1571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_284 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_123 p) (ec41470_7091_1_43 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_910 ec41470_7091_1_740) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1490 p r (ec41470_7091_1_1419 p r)

private theorem ec41470_7091_1_1572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_964) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_964 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1570 p r)

private theorem ec41470_7091_1_1573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_350 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec41470_7091_1_113 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_728 ec41470_7091_1_718) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1464 p r (ec41470_7091_1_1451 p r)

private theorem ec41470_7091_1_1574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_910 ec41470_7091_1_740) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1571 p r ((ec41470_7091_1_222 p).2.2.2.2.2.2.1 (ec41470_7091_1_1116 p))

private theorem ec41470_7091_1_1575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_728 ec41470_7091_1_718) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1573 p r (ec41470_7091_1_103 p ec41470_7091_1_56 ((by decide +kernel))).2.2.1

private theorem ec41470_7091_1_1576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_897 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_965 ec41470_7091_1_897) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_965 ec41470_7091_1_897 Bool.false Bool.true (ec41470_7091_1_1572 p r)

private theorem ec41470_7091_1_1577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 176541105392923443199999)) ec41470_7091_1_849) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_849 Bool.false (nat_lit 176541105392923443199999) (ec41470_7091_1_1575 p r)

private theorem ec41470_7091_1_1578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_966) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_966 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1574 p r)

private theorem ec41470_7091_1_1579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1_1092 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_293 p r) (ec41470_7091_1_85 p r)) (Nat.add ec41470_7091_1_696 ec41470_7091_1_704) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1485 p r (ec41470_7091_1_1461 p r)

private theorem ec41470_7091_1_1580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_907 ec41470_7091_1_916) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1506 p r (ec41470_7091_1_1449 p r)

private theorem ec41470_7091_1_1581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_293 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_102 p) (ec41470_7091_1_74 p r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_695 ec41470_7091_1_905) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1487 p r (ec41470_7091_1_1494 p r)

private theorem ec41470_7091_1_1582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_7091_1_337 ec41470_7091_1_145 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_707 ec41470_7091_1_689) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1486 p r (ec41470_7091_1_1498 p r)

private theorem ec41470_7091_1_1583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_707 ec41470_7091_1_689) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1582 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec41470_7091_1_1584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_141 p) ec41470_7091_1_46) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_742 ec41470_7091_1_900) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1421 p r (ec41470_7091_1_1510 p r)

private theorem ec41470_7091_1_1585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_742 ec41470_7091_1_900) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1584 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_7091_1_419 p) (ec41470_7091_1_100 p) Bool.false (nat_lit 8) (nat_lit 1) (ec41470_7091_1_417 p) ((by decide +kernel))).1 (ec41470_7091_1_899 p))

private theorem ec41470_7091_1_1586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_695 ec41470_7091_1_905) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1581 p r ((ec41470_7091_1_185 p r).2.2.2.2.2.2.2.2.2.2.1 ((ec41470_7091_1_185 p r).1 (ec41470_7091_1_819 p) (ec41470_7091_1_1071 p r)))

private theorem ec41470_7091_1_1587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1031 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1018 ec41470_7091_1_1031) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_1018 ec41470_7091_1_1031 Bool.false Bool.false (ec41470_7091_1_1580 p r)

private theorem ec41470_7091_1_1588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 80814104641535)) ec41470_7091_1_845) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_845 Bool.true (nat_lit 80814104641535) (ec41470_7091_1_1583 p r)

private theorem ec41470_7091_1_1589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_957) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_957 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1586 p r)

private theorem ec41470_7091_1_1590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_961) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_961 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1585 p r)

private theorem ec41470_7091_1_1591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_563 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_351 p) (ec41470_7091_1_387 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_862 ec41470_7091_1_803) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1550 p r (ec41470_7091_1_1295 p r)

private theorem ec41470_7091_1_1592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_862 ec41470_7091_1_803) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1591 p r ((ec41470_7091_1_537 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_7091_1_1074 p))

private theorem ec41470_7091_1_1593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1020 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_848 ec41470_7091_1_1020) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_848 ec41470_7091_1_1020 Bool.true Bool.false (ec41470_7091_1_1588 p r)

private theorem ec41470_7091_1_1594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1006 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_963 ec41470_7091_1_1006) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_963 ec41470_7091_1_1006 Bool.false Bool.false (ec41470_7091_1_1590 p r)

private theorem ec41470_7091_1_1595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1029 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_959 ec41470_7091_1_1029) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_959 ec41470_7091_1_1029 Bool.false Bool.false (ec41470_7091_1_1589 p r)

private theorem ec41470_7091_1_1596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1_958) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_958 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1592 p r)

private theorem ec41470_7091_1_1597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1_353 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_330 p) ec41470_7091_1_127) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_735 ec41470_7091_1_890) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1444 p r (ec41470_7091_1_1515 p r)

private theorem ec41470_7091_1_1598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_735 ec41470_7091_1_890) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1597 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_7091_1_330 p)).2.1 (ec41470_7091_1_93 p ec41470_7091_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 98))).1)

private theorem ec41470_7091_1_1599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 838860799)) ec41470_7091_1_953) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_953 Bool.true (nat_lit 838860799) (ec41470_7091_1_1598 p r)

private theorem ec41470_7091_1_1600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_960 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_955 ec41470_7091_1_960) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_955 ec41470_7091_1_960 Bool.true Bool.false (ec41470_7091_1_1599 p r)

private theorem ec41470_7091_1_1601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_880 ec41470_7091_1_926) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1537 p r (ec41470_7091_1_1433 p r)

private theorem ec41470_7091_1_1602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1047 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1016 ec41470_7091_1_1047) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_1016 ec41470_7091_1_1047 Bool.false Bool.true (ec41470_7091_1_1601 p r)

private theorem ec41470_7091_1_1603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_763 ec41470_7091_1_764) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1535 p r (ec41470_7091_1_1476 p)

private theorem ec41470_7091_1_1604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 10522669881599)) ec41470_7091_1_881) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_881 Bool.true (nat_lit 10522669881599) (ec41470_7091_1_1603 p r)

private theorem ec41470_7091_1_1605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_887 ec41470_7091_1_913) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1531 p r (ec41470_7091_1_1495 p r)

private theorem ec41470_7091_1_1606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1_350 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_326 p) ec41470_7091_1_127) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_727 ec41470_7091_1_871) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1473 p r (ec41470_7091_1_1540 p r)

private theorem ec41470_7091_1_1607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_727 ec41470_7091_1_871) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1606 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_7091_1_326 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_7091_1_67 p) ec41470_7091_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

private theorem ec41470_7091_1_1608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199999)) ec41470_7091_1_949) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_949 Bool.true (nat_lit 2693803488051199999) (ec41470_7091_1_1607 p r)

private theorem ec41470_7091_1_1609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1032 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_950 ec41470_7091_1_1032) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_950 ec41470_7091_1_1032 Bool.true Bool.true (ec41470_7091_1_1608 p r)

private theorem ec41470_7091_1_1610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1_74 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_8 p r) ec41470_7091_1_127) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_747 ec41470_7091_1_858) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1416 p r (ec41470_7091_1_1557 p r)

private theorem ec41470_7091_1_1611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_747 ec41470_7091_1_858) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1610 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_7091_1_8 p r)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_329 p) (ec41470_7091_1_8 p r) (ec41470_7091_1_93 p ec41470_7091_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 107))).1 (ec41470_7091_1_40 p r)))

private theorem ec41470_7091_1_1612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ (nat_lit 41104179199)) ec41470_7091_1_946) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r ec41470_7091_1_946 Bool.true (nat_lit 41104179199) (ec41470_7091_1_1611 p r)

private theorem ec41470_7091_1_1613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_698 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_947 ec41470_7091_1_698) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_947 ec41470_7091_1_698 Bool.true Bool.true (ec41470_7091_1_1612 p r)

private theorem ec41470_7091_1_1614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_893 ec41470_7091_1_1023) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1529 p r (ec41470_7091_1_1532 p r)

private theorem ec41470_7091_1_1615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_922 ec41470_7091_1_852) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1475 p r (ec41470_7091_1_1577 p r)

private theorem ec41470_7091_1_1616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_963 ec41470_7091_1_1006) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1594 p r (ec41470_7091_1_1408 p r)

private theorem ec41470_7091_1_1617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1046 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1040 ec41470_7091_1_1046) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_1040 ec41470_7091_1_1046 Bool.false Bool.false (ec41470_7091_1_1616 p r)

private theorem ec41470_7091_1_1618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_874 ec41470_7091_1_888) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1546 p r (ec41470_7091_1_1528 p r)

private theorem ec41470_7091_1_1619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1_394 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1_293 p r) (ec41470_7091_1_85 p r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_690 ec41470_7091_1_847) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1493 p r (ec41470_7091_1_1579 p r)

private theorem ec41470_7091_1_1620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_859 ec41470_7091_1_903) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1563 p r (ec41470_7091_1_1513 p r)

private theorem ec41470_7091_1_1621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1041 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1008 ec41470_7091_1_1041) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_1008 ec41470_7091_1_1041 Bool.false Bool.false (ec41470_7091_1_1620 p r)

private theorem ec41470_7091_1_1622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_947 ec41470_7091_1_698) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1613 p r (ec41470_7091_1_1504 p r)

private theorem ec41470_7091_1_1623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1037 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1000 ec41470_7091_1_1037) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_1000 ec41470_7091_1_1037 Bool.true Bool.true (ec41470_7091_1_1622 p r)

private theorem ec41470_7091_1_1624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_848 ec41470_7091_1_1020) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1593 p r (ec41470_7091_1_1564 p r)

private theorem ec41470_7091_1_1625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_878 ec41470_7091_1_1015) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1545 p r (ec41470_7091_1_1605 p r)

private theorem ec41470_7091_1_1626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_898 ec41470_7091_1_1011) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1516 p r (ec41470_7091_1_1615 p r)

private theorem ec41470_7091_1_1627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_869 ec41470_7091_1_883) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1566 p r (ec41470_7091_1_1604 p r)

private theorem ec41470_7091_1_1628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_955 ec41470_7091_1_960) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1600 p r (ec41470_7091_1_1596 p r)

private theorem ec41470_7091_1_1629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1013 ec41470_7091_1_1007) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1301 p r (ec41470_7091_1_1627 p r)

private theorem ec41470_7091_1_1630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_860 ec41470_7091_1_1010) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1565 p r (ec41470_7091_1_1618 p r)

private theorem ec41470_7091_1_1631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1022 ec41470_7091_1_1036) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1552 p r (ec41470_7091_1_1625 p r)

private theorem ec41470_7091_1_1632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1008 ec41470_7091_1_1041) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1621 p r (ec41470_7091_1_1614 p r)

private theorem ec41470_7091_1_1633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1064 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1057 ec41470_7091_1_1064) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_1057 ec41470_7091_1_1064 Bool.false Bool.true (ec41470_7091_1_1632 p r)

private theorem ec41470_7091_1_1634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1021 ec41470_7091_1_1035) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1569 p r (ec41470_7091_1_1626 p r)

private theorem ec41470_7091_1_1635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1054 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1056 ec41470_7091_1_1054) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_1056 ec41470_7091_1_1054 Bool.false Bool.false (ec41470_7091_1_1634 p r)

private theorem ec41470_7091_1_1636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1018 ec41470_7091_1_1031) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1587 p r (ec41470_7091_1_1630 p r)

private theorem ec41470_7091_1_1637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_950 ec41470_7091_1_1032) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1609 p r (ec41470_7091_1_1628 p r)

private theorem ec41470_7091_1_1638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1000 ec41470_7091_1_1037) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1623 p r (ec41470_7091_1_1624 p r)

private theorem ec41470_7091_1_1639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1058 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1052 ec41470_7091_1_1058) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_1052 ec41470_7091_1_1058 Bool.true Bool.false (ec41470_7091_1_1638 p r)

private theorem ec41470_7091_1_1640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1016 ec41470_7091_1_1047) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1602 p r (ec41470_7091_1_1637 p r)

private theorem ec41470_7091_1_1641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1056 ec41470_7091_1_1054) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1635 p r (ec41470_7091_1_1636 p r)

private theorem ec41470_7091_1_1642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1052 ec41470_7091_1_1058) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1639 p r (ec41470_7091_1_1631 p r)

private theorem ec41470_7091_1_1643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1088 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1087 ec41470_7091_1_1088) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_1087 ec41470_7091_1_1088 Bool.true Bool.false (ec41470_7091_1_1642 p r)

private theorem ec41470_7091_1_1644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1057 ec41470_7091_1_1064) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1633 p r (ec41470_7091_1_1640 p r)

private theorem ec41470_7091_1_1645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1111 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1107 ec41470_7091_1_1111) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r ec41470_7091_1_1107 ec41470_7091_1_1111 Bool.true Bool.true (ec41470_7091_1_1644 p r)

private theorem ec41470_7091_1_1646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1087 ec41470_7091_1_1088) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1643 p r (ec41470_7091_1_1641 p r)

private theorem ec41470_7091_1_1647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) ec41470_7091_1_1136 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add ec41470_7091_1_1122 ec41470_7091_1_1136) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1197 p r (ec41470_7091_1_1646 p r)

private theorem ec41470_7091_1_1649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1105 p r

private theorem ec41470_7091_1_1650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1_1092 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1_1106 p r

private theorem ec41470_7091_1_1651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (@LE.le Real Real.instLE (ec41470_7091_1_375 p r) (ec41470_7091_1_662 p)) → @LT.lt Real Real.instLT (ec41470_7091_1_662 p) (ec41470_7091_1_1648 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (@LE.le Real Real.instLE (ec41470_7091_1_375 p r) (ec41470_7091_1_662 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec41470_7091_1_1648 p r) (ec41470_7091_1_662 p) h

private theorem ec41470_7091_1_1652_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (@LE.le Real Real.instLE (ec41470_7091_1_375 p r) (ec41470_7091_1_662 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (@LE.le Real Real.instLE (ec41470_7091_1_375 p r) (ec41470_7091_1_662 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 90886812) ec41470_7091_1_369 (ec41470_7091_1_956 p r) (Nat.add ec41470_7091_1_997 ec41470_7091_1_1033) (ec41470_7091_1_1320 p r (ec41470_7091_1_1251 p r (ec41470_7091_1_1213 p r (ec41470_7091_1_1228 p r (ec41470_7091_1_988 p r ec41470_7091_1_750 Bool.false (nat_lit 3199) (ec41470_7091_1_1212 p r (ec41470_7091_1_95 (ec41470_7091_1_325 p) (ec41470_7091_1_8 p r) (ec41470_7091_1_1068 p) (ec41470_7091_1_1520 p r (ec41470_7091_1_1647 p r (ec41470_7091_1_1645 p r (ec41470_7091_1_1650 p r ec41470_7091_1_1078 ec41470_7091_1_1067 Bool.false Bool.true (ec41470_7091_1_1617 p r (ec41470_7091_1_1595 p r (ec41470_7091_1_1650 p r ec41470_7091_1_914 ec41470_7091_1_976 Bool.false Bool.false (ec41470_7091_1_1649 p r ec41470_7091_1_911 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1_1619 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_7091_1_274 p r) (ec41470_7091_1_44 p r)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_663 p) (ec41470_7091_1_1648 p r) ((ec41470_7091_1_656 p).1 ((ec41470_7091_1_453 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_305 p) (ec41470_7091_1_1073 p)) ((ec41470_7091_1_222 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_314 p) (OAI.NumberTheory.ABC.Effective.Params.H p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_7091_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 500))).1 (ec41470_7091_1_376 p)))) ((ec41470_7091_1_438 p).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 36) ec41470_7091_1_58 (ec41470_7091_1_527 p) ec41470_7091_1_437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_419 p) (nat_lit 0) ec41470_7091_1_111 (ec41470_7091_1_566 p) (ec41470_7091_1_885 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec41470_7091_1_684 p Bool.false Bool.false (ec41470_7091_1_610 p Bool.false (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_7091_1_556 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1_100 p) (nat_lit 0) ec41470_7091_1_155 (ec41470_7091_1_568 p) (ec41470_7091_1_813 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec41470_7091_1_28 p)).1)) (ec41470_7091_1_1028 p))))) (ec41470_7091_1_1651 p r h))))) (ec41470_7091_1_1578 p r)))) (ec41470_7091_1_1650 p r ec41470_7091_1_1026 ec41470_7091_1_1044 Bool.true Bool.true (ec41470_7091_1_1576 p r (ec41470_7091_1_1649 p r ec41470_7091_1_895 Bool.true (nat_lit 2693803488051199) (ec41470_7091_1_1507 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec41470_7091_1_663 p) (ec41470_7091_1_1648 p r) (ec41470_7091_1_1651 p r h) (ec41470_7091_1_1139 p))))) (ec41470_7091_1_1629 p r))))))))))))) ((by decide +kernel))

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1_1652_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1_1652_q842_oai
