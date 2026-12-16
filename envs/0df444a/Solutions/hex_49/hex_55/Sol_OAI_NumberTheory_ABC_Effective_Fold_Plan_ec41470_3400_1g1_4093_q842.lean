-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4093_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:53:19.590986+00:00
-- url     : https://prove2.me/submissions/61bb4ff9-9e74-4f9e-99b9-ec904ea00499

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
import Theorems.hex_8c.hex_a1.Thm_OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1g1_4092_q842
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
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_20.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_pow_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842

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

private theorem ec41470_3400_1_0 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec41470_3400_1_9 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec41470_3400_1_54 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_9 p).2

private theorem ec41470_3400_1_55 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_9 p).1

private theorem ec41470_3400_1_63 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_54 p).1

private theorem ec41470_3400_1_66 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_54 p).2

private theorem ec41470_3400_1_69 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec41470_3400_1_78 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_1 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_1 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_1 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p))) (@LE.le Real Real.instLE (ec41470_3400_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1_1 p)

private theorem ec41470_3400_1_107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_66 p).2.2

private theorem ec41470_3400_1_123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_107 p).1

private theorem ec41470_3400_1_124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_107 p).2

private theorem ec41470_3400_1_131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_124 p).1

private theorem ec41470_3400_1_160 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec41470_3400_1_89), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 s ec41470_3400_1_89 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 36) ec41470_3400_1_89

private theorem ec41470_3400_1_172 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec41470_3400_1_89) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_3400_1_89 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 36) ec41470_3400_1_89

private theorem ec41470_3400_1_176 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec41470_3400_1_140 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3400_1_140 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3400_1_140

private theorem ec41470_3400_1_181 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec41470_3400_1_89) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 36) ec41470_3400_1_89

private theorem ec41470_3400_1_182 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec41470_3400_1_89) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_3400_1_89 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 36) ec41470_3400_1_89

private theorem ec41470_3400_1_189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_111 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LE.le Real Real.instLE (ec41470_3400_1_111 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3400_1_111 p)

private theorem ec41470_3400_1_198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_87 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LE.le Real Real.instLE (ec41470_3400_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3400_1_87 p)

private theorem ec41470_3400_1_203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_3400_1_113)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) ec41470_3400_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842 (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_3400_1_113

private theorem ec41470_3400_1_225 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 8) (nat_lit 3) (nat_lit 2) ((by decide +kernel))

private theorem ec41470_3400_1_241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_82 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_82 p) → @LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_82 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_82 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_82 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_82 p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_82 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_82 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_82 p) → @LE.le Real Real.instLE (ec41470_3400_1_82 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_82 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_82 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)

private theorem ec41470_3400_1_352 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 6) (nat_lit 1) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_3400_1_359 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec41470_3400_1_360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_91)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_91)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_91) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_69 p ec41470_3400_1_91 ((by decide +kernel))).2

private theorem ec41470_3400_1_433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_94)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_111 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LE.le Real Real.instLE (ec41470_3400_1_111 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_94) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_189 p ec41470_3400_1_94 ((by decide +kernel))).2

private theorem ec41470_3400_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_510 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1_510 p))) (ec41470_3400_1_510 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1_510 p)

private theorem ec41470_3400_1_521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_508 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1_508 p))) (ec41470_3400_1_508 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1_508 p)

private theorem ec41470_3400_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1_514 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_3400_1_514 p)

private theorem ec41470_3400_1_535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_508 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_521 p).1

private theorem ec41470_3400_1_536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_510 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_519 p).1

private theorem ec41470_3400_1_549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_509 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_509 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_509 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_509 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p))) (@LE.le Real Real.instLE (ec41470_3400_1_509 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1_509 p)

private theorem ec41470_3400_1_576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec41470_3400_1_481 p) (OAI.NumberTheory.ABC.Effective.Params.H p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec41470_3400_1_481 p) (ec41470_3400_1_63 p)

private theorem ec41470_3400_1_625 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_3400_1_486 ec41470_3400_1_103) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_3400_1_103) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_3400_1_103) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_3400_1_486 ec41470_3400_1_103 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_3400_1_628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (ec41470_3400_1_16 p)) (@Nat.cast Real Real.instNatCast (ec41470_3400_1_466 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq_q842 (ec41470_3400_1_16 p) (ec41470_3400_1_466 p) (ec41470_3400_1_124 p).2.1

private theorem ec41470_3400_1_638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3400_1_477 (ec41470_3400_1_156 p)) (ec41470_3400_1_156 p) Bool.false (nat_lit 8) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3400_1_477 (ec41470_3400_1_156 p) Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 8))

private theorem ec41470_3400_1_680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_461 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_405 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_461 p) → @LT.lt Real Real.instLT (ec41470_3400_1_405 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_461 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_405 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_461 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1_405 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_461 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_405 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_461 p) → @LE.le Real Real.instLE (ec41470_3400_1_405 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_461 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_405 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_461 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1_405 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_461 p) → @LE.le Real Real.instLE (ec41470_3400_1_461 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_405 p) → @LE.le Real Real.instLE (ec41470_3400_1_405 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_461 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_405 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_461 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_405 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)

private theorem ec41470_3400_1_681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_657 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_657 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_657 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_657 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p))) (@LE.le Real Real.instLE (ec41470_3400_1_657 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1_657 p)

private theorem ec41470_3400_1_685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_657 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_657 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_657 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p))) (@LE.le Real Real.instLE (ec41470_3400_1_657 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_681 p).2

private theorem ec41470_3400_1_731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1_723 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_723 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_3400_1_723 p)

private theorem ec41470_3400_1_811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec41470_3400_1_468 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec41470_3400_1_144 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1_468 p) (ec41470_3400_1_144 p) Bool.false (nat_lit 1) (nat_lit 0) (ec41470_3400_1_176 (ec41470_3400_1_144 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

private theorem ec41470_3400_1_835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_514 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_553 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_514 p) → @LT.lt Real Real.instLT (ec41470_3400_1_553 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_553 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1_553 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_514 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_553 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_514 p) → @LE.le Real Real.instLE (ec41470_3400_1_553 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_553 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1_553 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_514 p) → @LE.le Real Real.instLE (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_553 p) → @LE.le Real Real.instLE (ec41470_3400_1_553 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_514 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_553 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_514 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_553 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)

private theorem ec41470_3400_1_861 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_522 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_3400_1_535 p) (ec41470_3400_1_55 p)

private theorem ec41470_3400_1_863 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p) ec41470_3400_1_89 (ec41470_3400_1_828 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_160 (ec41470_3400_1_828 p)

private theorem ec41470_3400_1_864 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_89 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_172 (ec41470_3400_1_828 p)

private theorem ec41470_3400_1_874 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_89 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_182 (ec41470_3400_1_828 p)

private theorem ec41470_3400_1_888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_87 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_518 p) (ec41470_3400_1_87 p) (ec41470_3400_1_536 p) (ec41470_3400_1_0 p)

private theorem ec41470_3400_1_910 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_110 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850

private theorem ec41470_3400_1_913 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_110 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850

private theorem ec41470_3400_1_915 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 ec41470_3400_1_110 ec41470_3400_1_850 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850

private theorem ec41470_3400_1_975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) ec41470_3400_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_198 p ec41470_3400_1_113 ((by decide +kernel))).2.1 (ec41470_3400_1_888 p)

private theorem ec41470_3400_1_979 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec41470_3400_1_657 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 8) (ec41470_3400_1_156 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1_657 p) (ec41470_3400_1_156 p) Bool.false (nat_lit 8) (nat_lit 0) (ec41470_3400_1_638 p)

private theorem ec41470_3400_1_981 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_948 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_948 p) → @LT.lt Real Real.instLT (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_948 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_948 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_948 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_948 p) → @LE.le Real Real.instLE (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_948 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_948 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_948 p) → @LE.le Real Real.instLE (ec41470_3400_1_948 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LE.le Real Real.instLE (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_948 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_102 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_948 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_102 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)

private theorem ec41470_3400_1_1004 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_730 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_690 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_730 p) → @LT.lt Real Real.instLT (ec41470_3400_1_690 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_730 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_690 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_730 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1_690 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_730 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_690 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_730 p) → @LE.le Real Real.instLE (ec41470_3400_1_690 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_730 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_690 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_730 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1_690 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_730 p) → @LE.le Real Real.instLE (ec41470_3400_1_730 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_690 p) → @LE.le Real Real.instLE (ec41470_3400_1_690 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_730 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_690 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_730 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_690 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)

private theorem ec41470_3400_1_1244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.H p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_481 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec41470_3400_1_360 p).1 (ec41470_3400_1_861 p)) (ec41470_3400_1_576 p)

private theorem ec41470_3400_1_1303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_1037 p) ec41470_3400_1_512) (ec41470_3400_1_1037 p) Bool.false (nat_lit 1) (nat_lit 6) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right_q842 (ec41470_3400_1_1037 p) ec41470_3400_1_512 Bool.false (nat_lit 1) (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv_q842 ec41470_3400_1_484 Bool.false (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 6)))

private theorem ec41470_3400_1_1398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p) ec41470_3400_1_13 (ec41470_3400_1_336 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_181 (ec41470_3400_1_828 p) ec41470_3400_1_13 (ec41470_3400_1_657 p) (ec41470_3400_1_336 p) (ec41470_3400_1_863 p)

private theorem ec41470_3400_1_1414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_102 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_355 (OAI.NumberTheory.ABC.Effective.Params.H p) ec41470_3400_1_94) (ec41470_3400_1_102 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) ec41470_3400_1_94 ((by decide +kernel))).2.1 (ec41470_3400_1_1244 p)) (ec41470_3400_1_66 p).1

private theorem ec41470_3400_1_1446 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 ec41470_3400_1_5 ec41470_3400_1_319 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 ec41470_3400_1_5 ec41470_3400_1_702 ec41470_3400_1_319 ec41470_3400_1_915

private theorem ec41470_3400_1_1619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_156 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_513 p) (ec41470_3400_1_156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_514 p) (ec41470_3400_1_513 p) (ec41470_3400_1_975 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_513 p) (ec41470_3400_1_514 p) (ec41470_3400_1_203 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_156 p) (ec41470_3400_1_513 p) (ec41470_3400_1_628 p))

private theorem ec41470_3400_1_1766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_657 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_156 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3400_1_657 p) (ec41470_3400_1_156 p) Bool.false (nat_lit 8) (nat_lit 1) (ec41470_3400_1_638 p) ((by decide +kernel))).1 (ec41470_3400_1_1619 p)

private theorem ec41470_3400_1_2075 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1_948 p) (ec41470_3400_1_860 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec41470_3400_1_514 p) (ec41470_3400_1_723 p) (ec41470_3400_1_553 p) (ec41470_3400_1_948 p) (ec41470_3400_1_860 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec41470_3400_1_609 p (ec41470_3400_1_723 p)) (ec41470_3400_1_948 p) (ec41470_3400_1_1034 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec41470_3400_1_514 p) (ec41470_3400_1_723 p) (ec41470_3400_1_693 p) (ec41470_3400_1_844 p) (ec41470_3400_1_1034 p) (ec41470_3400_1_525 p) (ec41470_3400_1_731 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec41470_3400_1_514 p) ec41470_3400_1_140 (ec41470_3400_1_844 p) (ec41470_3400_1_844 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec41470_3400_1_844 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec41470_3400_1_723 p) (ec41470_3400_1_514 p) (ec41470_3400_1_844 p) (ec41470_3400_1_693 p) (ec41470_3400_1_1034 p) (ec41470_3400_1_731 p) (ec41470_3400_1_525 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec41470_3400_1_514 p) (ec41470_3400_1_844 p) ec41470_3400_1_140 (ec41470_3400_1_844 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec41470_3400_1_844 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec41470_3400_1_860 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1_723 p) (ec41470_3400_1_553 p) Bool.false (nat_lit 1) (nat_lit 0) (ec41470_3400_1_176 (ec41470_3400_1_553 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842))

private theorem ec41470_3400_1_2079 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_702 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 (Nat.add ec41470_3400_1_348 ec41470_3400_1_485) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_702 (nat_lit 0) (ec41470_3400_1_132 ec41470_3400_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_3400_1_911) (ec41470_3400_1_913 ec41470_3400_1_5 ec41470_3400_1_702 ec41470_3400_1_319 ec41470_3400_1_915) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3400_1_911 ec41470_3400_1_348 ec41470_3400_1_485 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3400_1_911 ec41470_3400_1_255 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3400_1_911 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_140 (nat_lit 0) ec41470_3400_1_162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_3400_1_911) (ec41470_3400_1_910 (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_3400_1_1446) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3400_1_911 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_3400_1_140) ec41470_3400_1_702 ec41470_3400_1_279 ec41470_3400_1_234 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3400_1_911 ec41470_3400_1_140 ec41470_3400_1_183 (nat_lit 10000000000) (ec41470_3400_1_913 (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_3400_1_1446)) (ec41470_3400_1_910 ec41470_3400_1_5 ec41470_3400_1_702 ec41470_3400_1_319 ec41470_3400_1_915) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_3400_1_702 ec41470_3400_1_140 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_3400_1_625)))

private theorem ec41470_3400_1_2085 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_111 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_702 (ec41470_3400_1_111 p) ec41470_3400_1_2079 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_3400_1_2095 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_468 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_144 p) (ec41470_3400_1_468 p) ((ec41470_3400_1_78 p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_111 p) (ec41470_3400_1_1 p) (ec41470_3400_1_2085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_1 p) (ec41470_3400_1_111 p) (ec41470_3400_1_131 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_468 p) (ec41470_3400_1_144 p) (ec41470_3400_1_811 p))

private theorem ec41470_3400_1_2099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_835 p).1 (ec41470_3400_1_975 p) ((ec41470_3400_1_549 p).2.1 ((ec41470_3400_1_433 p).1 (ec41470_3400_1_2085 p)))

private theorem ec41470_3400_1_2229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_981 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_860 p) (ec41470_3400_1_948 p) (ec41470_3400_1_2099 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_948 p) (ec41470_3400_1_860 p) (ec41470_3400_1_2075 p))) (ec41470_3400_1_1414 p)

private theorem ec41470_3400_1_2234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_241 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_1024 p) (ec41470_3400_1_82 p) (ec41470_3400_1_2229 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_82 p) (ec41470_3400_1_1024 p) (ec41470_3400_1_123 p))) (ec41470_3400_1_1244 p)

private theorem ec41470_3400_1_2258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_680 p).1 (ec41470_3400_1_2095 p) (ec41470_3400_1_2234 p)

private theorem ec41470_3400_1_2268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_1004 p).1 (ec41470_3400_1_2258 p) ((ec41470_3400_1_685 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p) (Nat.add ec41470_3400_1_349 ec41470_3400_1_467) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_657 p) (nat_lit 0) ec41470_3400_1_266 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3400_1_870 p)) (ec41470_3400_1_864 p ec41470_3400_1_13 (ec41470_3400_1_657 p) (ec41470_3400_1_336 p) (ec41470_3400_1_863 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1_870 p) ec41470_3400_1_349 ec41470_3400_1_467 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1_870 p) ec41470_3400_1_260 Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1_870 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_156 p) (nat_lit 0) ec41470_3400_1_165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1_870 p)) (ec41470_3400_1_874 p (nat_lit 1) (ec41470_3400_1_156 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec41470_3400_1_1398 p)) (ec41470_3400_1_1619 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1_870 p) (ec41470_3400_1_222 p) (ec41470_3400_1_657 p) ec41470_3400_1_239 ec41470_3400_1_248 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1_870 p) (ec41470_3400_1_156 p) ec41470_3400_1_177 (nat_lit 8) (ec41470_3400_1_864 p (nat_lit 1) (ec41470_3400_1_156 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec41470_3400_1_1398 p))) (ec41470_3400_1_874 p ec41470_3400_1_13 (ec41470_3400_1_657 p) (ec41470_3400_1_336 p) (ec41470_3400_1_863 p)) (ec41470_3400_1_979 p)))))

private theorem ec41470_3400_1_2272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_1212 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_1037 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 6))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3400_1_1212 p) (ec41470_3400_1_1037 p) Bool.false (nat_lit 1) (nat_lit 6) (ec41470_3400_1_1303 p) ((by decide +kernel))).1 (ec41470_3400_1_2268 p)

private theorem ec41470_3400_1g1_7 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec41470_3400_1g1_26 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec41470_3400_1g1_36 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 6)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv_q842 Bool.false (nat_lit 6)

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

private theorem ec41470_3400_1g1_76 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_2 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_2 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_2 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_2 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p))) (@LE.le Real Real.instLE (ec41470_3400_1g1_2 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1g1_2 p)

private theorem ec41470_3400_1g1_93 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_59 p).2.2

private theorem ec41470_3400_1g1_110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_93 p).2

private theorem ec41470_3400_1g1_112 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_93 p).1

private theorem ec41470_3400_1g1_113 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_2 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_76 p).1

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

private theorem ec41470_3400_1g1_290 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_3400_1g1_292 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 6) (nat_lit 1) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_3400_1g1_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_107)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_107)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_107) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_55 p ec41470_3400_1g1_107 ((by decide +kernel))).2

private theorem ec41470_3400_1g1_296 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec41470_3400_1g1_297 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec41470_3400_1g1_300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_83)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_83)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_83) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_55 p ec41470_3400_1g1_83 ((by decide +kernel))).2

private theorem ec41470_3400_1g1_332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_83)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_300 p).2.1

private theorem ec41470_3400_1g1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_86)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_86)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_86) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_150 p ec41470_3400_1g1_86 ((by decide +kernel))).2

private theorem ec41470_3400_1g1_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_82)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_82)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_82) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_150 p ec41470_3400_1g1_82 ((by decide +kernel))).2

private theorem ec41470_3400_1g1_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_2 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1g1_2 p) (ec41470_3400_1g1_81 p) (ec41470_3400_1g1_133 p)

private theorem ec41470_3400_1g1_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_86)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_357 p).2.1

private theorem ec41470_3400_1g1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_82)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_358 p).2.1

private theorem ec41470_3400_1g1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_77 p) ec41470_3400_1g1_73)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_77 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_167 p ec41470_3400_1g1_73 ((by decide +kernel))).2.2.1

private theorem ec41470_3400_1g1_449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1g1_432 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1g1_432 p))) (ec41470_3400_1g1_432 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1g1_432 p)

private theorem ec41470_3400_1g1_452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_435 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_3400_1g1_435 p)

private theorem ec41470_3400_1g1_453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1g1_434 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1g1_434 p))) (ec41470_3400_1g1_434 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1g1_434 p)

private theorem ec41470_3400_1g1_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1g1_434 p))) (ec41470_3400_1g1_434 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_453 p).2

private theorem ec41470_3400_1g1_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1g1_432 p))) (ec41470_3400_1g1_432 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_449 p).2

private theorem ec41470_3400_1g1_456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1g1_432 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_449 p).1

private theorem ec41470_3400_1g1_457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1g1_434 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_453 p).1

private theorem ec41470_3400_1g1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_433 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_433 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_433 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_433 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p))) (@LE.le Real Real.instLE (ec41470_3400_1g1_433 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1g1_433 p)

private theorem ec41470_3400_1g1_468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_433 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_458 p).1

private theorem ec41470_3400_1g1_487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_80 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_387 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_80 p) → @LT.lt Real Real.instLT (ec41470_3400_1g1_387 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_80 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_387 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_80 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1g1_387 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_80 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_387 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_80 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_387 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_80 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_387 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_80 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1g1_387 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_80 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_80 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_387 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_387 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_387 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_387 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)

private theorem ec41470_3400_1g1_489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_395 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_395 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LT.lt Real Real.instLT (ec41470_3400_1g1_395 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_395 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_395 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_395 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1g1_395 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_395 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_395 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_395 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_395 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_395 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_395 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_395 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1g1_395 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_395 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_395 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_395 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_395 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_395 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_395 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_395 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_395 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_395 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_395 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_395 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_144 p (ec41470_3400_1g1_395 p)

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

private theorem ec41470_3400_1g1_581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1g1_557 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_557 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_580 p).1

private theorem ec41470_3400_1g1_613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_432 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_3400_1g1_432 p)).2.1 (ec41470_3400_1g1_130 p ec41470_3400_1g1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1

private theorem ec41470_3400_1g1_614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_434 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_434 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_3400_1g1_434 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_3400_1g1_77 p) ec41470_3400_1g1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

private theorem ec41470_3400_1g1_617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_612 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_612 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_3400_1g1_612 p)

private theorem ec41470_3400_1g1_678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec41470_3400_1g1_385 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec41470_3400_1g1_122 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1g1_385 p) (ec41470_3400_1g1_122 p) Bool.false (nat_lit 1) (nat_lit 0) (ec41470_3400_1g1_143 (ec41470_3400_1g1_122 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

private theorem ec41470_3400_1g1_698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_435 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_475 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_435 p) → @LT.lt Real Real.instLT (ec41470_3400_1g1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_435 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_475 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_435 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1g1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_435 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_475 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_435 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_435 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_475 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_435 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1g1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_435 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_435 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_475 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_435 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_475 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_435 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_475 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)

private theorem ec41470_3400_1g1_707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_381 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_539 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_381 p) → @LT.lt Real Real.instLT (ec41470_3400_1g1_539 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_381 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_539 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_381 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1g1_539 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_381 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_539 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_381 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_539 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_381 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_539 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_381 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1g1_539 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_381 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_381 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_539 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_539 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_381 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_539 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_381 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_539 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)

private theorem ec41470_3400_1g1_720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_440 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_3400_1g1_457 p) (ec41470_3400_1g1_53 p)

private theorem ec41470_3400_1g1_721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_431 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_435 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1g1_431 p) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_191 p)

private theorem ec41470_3400_1g1_722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_440 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_3400_1g1_440 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_3400_1g1_53 p) (ec41470_3400_1g1_457 p)

private theorem ec41470_3400_1g1_729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_78 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p)

private theorem ec41470_3400_1g1_733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_78 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p)

private theorem ec41470_3400_1g1_734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p)

private theorem ec41470_3400_1g1_747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_446 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_77 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_3400_1g1_446 p) (ec41470_3400_1g1_77 p) (ec41470_3400_1g1_26 p) (ec41470_3400_1g1_456 p)

private theorem ec41470_3400_1g1_770 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_100 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712

private theorem ec41470_3400_1g1_773 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_100 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712

private theorem ec41470_3400_1g1_775 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712 ec41470_3400_1g1_100 ec41470_3400_1g1_712 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712

private theorem ec41470_3400_1g1_777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_140 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_431 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1g1_140 p) (ec41470_3400_1g1_431 p) (ec41470_3400_1g1_532 p)

private theorem ec41470_3400_1g1_823 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_3400_1g1_594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec41470_3400_1g1_594 Bool.false (nat_lit 10000000000) (nat_lit 1) ec41470_3400_1g1_529

private theorem ec41470_3400_1g1_834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_77 p) ec41470_3400_1g1_108) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_167 p ec41470_3400_1g1_108 ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_446 p) (ec41470_3400_1g1_77 p) (ec41470_3400_1g1_456 p) (ec41470_3400_1g1_26 p))

private theorem ec41470_3400_1g1_837 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_807 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_807 p) → @LT.lt Real Real.instLT (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_807 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_807 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_807 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_807 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_807 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_807 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_807 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_807 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_807 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_807 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)

private theorem ec41470_3400_1g1_840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_385 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_122 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1g1_385 p) (ec41470_3400_1g1_122 p) (ec41470_3400_1g1_678 p)

private theorem ec41470_3400_1g1_930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_870 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_870 p) (ec41470_3400_1g1_112 p)

private theorem ec41470_3400_1g1_958 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_742 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_584 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_742 p) → @LT.lt Real Real.instLT (ec41470_3400_1g1_584 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_742 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_584 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_742 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1g1_584 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_742 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_584 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_742 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_584 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_742 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_584 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_742 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1g1_584 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_742 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_742 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_584 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_584 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_742 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_584 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_742 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_584 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)

private theorem ec41470_3400_1g1_1185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), @LT.lt Real Real.instLT (ec41470_3400_1g1_1175 p) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_1175 p) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_1175 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec41470_3400_1g1_1175 p)

private theorem ec41470_3400_1g1_1276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_987 p) ec41470_3400_1g1_429) (ec41470_3400_1g1_987 p) Bool.false (nat_lit 1) (nat_lit 6) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right_q842 (ec41470_3400_1g1_987 p) ec41470_3400_1g1_429 Bool.false (nat_lit 1) (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv_q842 ec41470_3400_1g1_383 Bool.false (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 6)))

private theorem ec41470_3400_1g1_1318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) ec41470_3400_1g1_11 (ec41470_3400_1g1_282 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) ec41470_3400_1g1_11 (ec41470_3400_1g1_557 p) (ec41470_3400_1g1_282 p) (ec41470_3400_1g1_734 p)

private theorem ec41470_3400_1g1_1343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_84 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_291 (OAI.NumberTheory.ABC.Effective.Params.H p) ec41470_3400_1g1_82) (ec41470_3400_1g1_84 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) ec41470_3400_1g1_82 ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_399 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec41470_3400_1g1_55 p ec41470_3400_1g1_103 ((by decide +kernel))).2.1 (ec41470_3400_1g1_720 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec41470_3400_1g1_399 p) (ec41470_3400_1g1_52 p).1))) (ec41470_3400_1g1_59 p).1

private theorem ec41470_3400_1g1_1381 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712 ec41470_3400_1g1_0 ec41470_3400_1g1_279 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712 ec41470_3400_1g1_0 ec41470_3400_1g1_594 ec41470_3400_1g1_279 ec41470_3400_1g1_775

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

private theorem ec41470_3400_1g1_1753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_557 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_140 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3400_1g1_557 p) (ec41470_3400_1g1_140 p) Bool.false (nat_lit 8) (nat_lit 1) (ec41470_3400_1g1_548 p) ((by decide +kernel))).1 (ec41470_3400_1g1_1569 p)

private theorem ec41470_3400_1g1_1962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p) ec41470_3400_1g1_39 (ec41470_3400_1g1_1201 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p) ec41470_3400_1g1_39 (ec41470_3400_1g1_1004 p) (ec41470_3400_1g1_1201 p) (ec41470_3400_1g1_1523 p)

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

private theorem ec41470_3400_1g1_2098 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_807 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_723 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_723 p) (ec41470_3400_1g1_2081 p)

private theorem ec41470_3400_1g1_2109 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_698 p).1 (ec41470_3400_1g1_834 p) ((ec41470_3400_1g1_458 p).2.1 ((ec41470_3400_1g1_358 p).1 (ec41470_3400_1g1_2092 p)))

private theorem ec41470_3400_1g1_2111 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_435 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_475 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_698 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3400_1g1_2109 p)

private theorem ec41470_3400_1g1_2178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8403704860411175970884532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8403704860411175970884532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)

private theorem ec41470_3400_1g1_2180 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8403704860411175970884532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8403704860411175970884532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)

private theorem ec41470_3400_1g1_2182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8403704860411175970884532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8403704860411175970884532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8403704860411175970884532) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)

private theorem ec41470_3400_1g1_2185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)

private theorem ec41470_3400_1g1_2186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1g1_2176 p)

private theorem ec41470_3400_1g1_2187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1g1_2176 p)

private theorem ec41470_3400_1g1_2188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3400_1g1_2176 p)

private theorem ec41470_3400_1g1_2190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3400_1g1_2176 p)

private theorem ec41470_3400_1g1_2193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1g1_2176 p)

private theorem ec41470_3400_1g1_2194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1g1_2176 p)

private theorem ec41470_3400_1g1_2197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1g1_2176 p)

private theorem ec41470_3400_1g1_2199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_3400_1g1_2176 p)

private theorem ec41470_3400_1g1_2201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec41470_3400_1g1_2176 p)

private theorem ec41470_3400_1g1_2204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1g1_2176 p)

private theorem ec41470_3400_1g1_2205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_3400_1g1_2176 p)

private theorem ec41470_3400_1g1_2212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_61 ec41470_3400_1g1_1081 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3400_1g1_61) (Nat.mul n ec41470_3400_1g1_1081) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2187 p ec41470_3400_1g1_61 ec41470_3400_1g1_1081

private theorem ec41470_3400_1g1_2215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_420 ec41470_3400_1g1_996 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3400_1g1_420) (Nat.mul n ec41470_3400_1g1_996) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2187 p ec41470_3400_1g1_420 ec41470_3400_1g1_996

private theorem ec41470_3400_1g1_2259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_837 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_723 p) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_2109 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_723 p) (ec41470_3400_1g1_2081 p))) (ec41470_3400_1g1_1343 p)

private theorem ec41470_3400_1g1_2263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_807 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_837 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3400_1g1_2259 p)

private theorem ec41470_3400_1g1_2264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_487 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_870 p) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_2259 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_870 p) (ec41470_3400_1g1_112 p))) ((ec41470_3400_1g1_300 p).1 (ec41470_3400_1g1_720 p))

private theorem ec41470_3400_1g1_2265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_387 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_487 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3400_1g1_2264 p)

private theorem ec41470_3400_1g1_2286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_707 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_122 p) (ec41470_3400_1g1_385 p) ((ec41470_3400_1g1_76 p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_81 p) (ec41470_3400_1g1_2 p) (ec41470_3400_1g1_2092 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1g1_2 p) (ec41470_3400_1g1_81 p) (ec41470_3400_1g1_133 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1g1_385 p) (ec41470_3400_1g1_122 p) (ec41470_3400_1g1_678 p))) (ec41470_3400_1g1_2264 p)

private theorem ec41470_3400_1g1_2287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_381 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_539 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_707 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3400_1g1_2286 p)

private theorem ec41470_3400_1g1_2293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_958 p).1 (ec41470_3400_1g1_2286 p) ((ec41470_3400_1g1_580 p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) (Nat.add ec41470_3400_1g1_293 ec41470_3400_1g1_396) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_557 p) (nat_lit 0) (ec41470_3400_1g1_118 ec41470_3400_1g1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3400_1g1_727 p)) (ec41470_3400_1g1_733 p ec41470_3400_1g1_11 (ec41470_3400_1g1_557 p) (ec41470_3400_1g1_282 p) (ec41470_3400_1g1_734 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1g1_727 p) ec41470_3400_1g1_293 ec41470_3400_1g1_396 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1g1_727 p) ec41470_3400_1g1_219 Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1g1_727 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_140 p) (nat_lit 0) ec41470_3400_1g1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1g1_727 p)) (ec41470_3400_1g1_729 p (nat_lit 1) (ec41470_3400_1g1_140 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec41470_3400_1g1_1318 p)) (ec41470_3400_1g1_1569 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1g1_727 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec41470_3400_1g1_140 p)) (ec41470_3400_1g1_557 p) ec41470_3400_1g1_233 ec41470_3400_1g1_237 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1g1_727 p) (ec41470_3400_1g1_140 p) ec41470_3400_1g1_160 (nat_lit 8) (ec41470_3400_1g1_733 p (nat_lit 1) (ec41470_3400_1g1_140 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec41470_3400_1g1_1318 p))) (ec41470_3400_1g1_729 p ec41470_3400_1g1_11 (ec41470_3400_1g1_557 p) (ec41470_3400_1g1_282 p) (ec41470_3400_1g1_734 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1g1_557 p) (ec41470_3400_1g1_140 p) Bool.false (nat_lit 8) (nat_lit 0) (ec41470_3400_1g1_548 p))))))

private theorem ec41470_3400_1g1_2295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_742 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_584 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_958 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3400_1g1_2293 p)

private theorem ec41470_3400_1g1_2296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_1175 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_987 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 6))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3400_1g1_1175 p) (ec41470_3400_1g1_987 p) Bool.false (nat_lit 1) (nat_lit 6) (ec41470_3400_1g1_1276 p) ((by decide +kernel))).1 (ec41470_3400_1g1_2293 p)

private theorem ec41470_3400_1g1_2298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_899 (ec41470_3400_1g1_2165 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_899 (ec41470_3400_1g1_464 p) (ec41470_3400_1g1_2165 p) (ec41470_3400_1g1_2185 p)

private theorem ec41470_3400_1g1_2300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_2169 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_2267 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_2169 ec41470_3400_1g1_2267) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_2169 ec41470_3400_1g1_2267

private theorem ec41470_3400_1g1_2303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_2169 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_2267 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_2169 ec41470_3400_1g1_2267) (Bool.or Bool.false t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2300 p Bool.false

private theorem ec41470_3400_1g1_2305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_2169 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_2267 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_2169 ec41470_3400_1g1_2267) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2303 p Bool.true

private theorem ec41470_3400_1g1_2341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1g1_464 p))) (Nat.mul (nat_lit 65536) ec41470_3400_1g1_1385) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2194 p (ec41470_3400_1g1_464 p) ec41470_3400_1g1_1385 (nat_lit 65536) (ec41470_3400_1g1_2178 p ec41470_3400_1g1_899 (ec41470_3400_1g1_464 p) (ec41470_3400_1g1_2165 p) (ec41470_3400_1g1_2185 p))

private theorem ec41470_3400_1g1_2343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1517 p) (Nat.add ec41470_3400_1g1_274 ec41470_3400_1g1_393) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1g1_1517 p) ec41470_3400_1g1_274 ec41470_3400_1g1_393 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1g1_1517 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_1004 p) (nat_lit 0) ec41470_3400_1g1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1g1_1517 p)) (ec41470_3400_1g1_1525 p ec41470_3400_1g1_39 (ec41470_3400_1g1_1004 p) (ec41470_3400_1g1_1201 p) (ec41470_3400_1g1_1523 p)) (ec41470_3400_1g1_2293 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1g1_1517 p) (ec41470_3400_1g1_1004 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec41470_3400_1g1_1175 p)) ec41470_3400_1g1_236 ec41470_3400_1g1_204 (ec41470_3400_1g1_1524 p ec41470_3400_1g1_39 (ec41470_3400_1g1_1004 p) (ec41470_3400_1g1_1201 p) (ec41470_3400_1g1_1523 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1g1_1517 p) (ec41470_3400_1g1_1175 p) ec41470_3400_1g1_146 (nat_lit 6) (ec41470_3400_1g1_1525 p (nat_lit 1) (ec41470_3400_1g1_1175 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec41470_3400_1g1_1962 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1g1_1175 p) (ec41470_3400_1g1_987 p) Bool.false (nat_lit 1) (nat_lit 5) (ec41470_3400_1g1_1276 p)))

private theorem ec41470_3400_1g1_2368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_1175 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p) (Nat.add ec41470_3400_1g1_274 ec41470_3400_1g1_393) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_1175 p) (nat_lit 0) (ec41470_3400_1g1_137 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3400_1g1_1517 p)) (ec41470_3400_1g1_1524 p (nat_lit 1) (ec41470_3400_1g1_1175 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec41470_3400_1g1_1962 p)) (nat_lit 5) ((by decide +kernel)) (ec41470_3400_1g1_2343 p)

private theorem ec41470_3400_1g1_2374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_54) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_888) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_888 ec41470_3400_1g1_54 (ec41470_3400_1g1_2160 p) (ec41470_3400_1g1_2298 p)

private theorem ec41470_3400_1g1_2375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) ec41470_3400_1g1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_888) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_888 ec41470_3400_1g1_54 (ec41470_3400_1g1_2160 p) (ec41470_3400_1g1_2298 p)

private theorem ec41470_3400_1g1_2377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_888 (ec41470_3400_1g1_2160 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_888 ec41470_3400_1g1_54 (ec41470_3400_1g1_2160 p) (ec41470_3400_1g1_2298 p)

private theorem ec41470_3400_1g1_2381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_2277 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_2290 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_2277 ec41470_3400_1g1_2290) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_2277 ec41470_3400_1g1_2290

private theorem ec41470_3400_1g1_2382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) ec41470_3400_1g1_2339 Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 ec41470_3400_1g1_2339) Bool.true → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_2339

private theorem ec41470_3400_1g1_2383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_2277 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_2290 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_2277 ec41470_3400_1g1_2290) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2381 p Bool.true

private theorem ec41470_3400_1g1_2385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_2277 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_2290 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_2277 ec41470_3400_1g1_2290) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2383 p Bool.true

private theorem ec41470_3400_1g1_2392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_552 p) ec41470_3400_1g1_1493 → @LT.lt Real Real.instLT (ec41470_3400_1g1_491 p) (ec41470_3400_1g1_552 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1397 ec41470_3400_1g1_1493) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2197 p (ec41470_3400_1g1_491 p) (ec41470_3400_1g1_552 p) ec41470_3400_1g1_1397 ec41470_3400_1g1_1493 (ec41470_3400_1g1_2341 p)

private theorem ec41470_3400_1g1_2429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_423 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_878) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_878 (ec41470_3400_1g1_423 p) (ec41470_3400_1g1_2157 p) (ec41470_3400_1g1_2377 p)

private theorem ec41470_3400_1g1_2430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_423 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_878) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_878 (ec41470_3400_1g1_423 p) (ec41470_3400_1g1_2157 p) (ec41470_3400_1g1_2377 p)

private theorem ec41470_3400_1g1_2431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_878 (ec41470_3400_1g1_2157 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_878 (ec41470_3400_1g1_423 p) (ec41470_3400_1g1_2157 p) (ec41470_3400_1g1_2377 p)

private theorem ec41470_3400_1g1_2450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec41470_3400_1g1_63 p)) ec41470_3400_1g1_1254 → @Eq Real (ec41470_3400_1g1_423 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec41470_3400_1g1_63 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1367 ec41470_3400_1g1_1254) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2205 p (ec41470_3400_1g1_423 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec41470_3400_1g1_63 p)) ec41470_3400_1g1_1367 ec41470_3400_1g1_1254 (ec41470_3400_1g1_2429 p)

private theorem ec41470_3400_1g1_2455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) ec41470_3400_1g1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_860) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_860 ec41470_3400_1g1_60 (ec41470_3400_1g1_2150 p) (ec41470_3400_1g1_2431 p)

private theorem ec41470_3400_1g1_2456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_860) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_860 ec41470_3400_1g1_60 (ec41470_3400_1g1_2150 p) (ec41470_3400_1g1_2431 p)

private theorem ec41470_3400_1g1_2459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_860 (ec41470_3400_1g1_2150 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_860 ec41470_3400_1g1_60 (ec41470_3400_1g1_2150 p) (ec41470_3400_1g1_2431 p)

private theorem ec41470_3400_1g1_2481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_572 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_855) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_855 (ec41470_3400_1g1_572 p) (ec41470_3400_1g1_2144 p) (ec41470_3400_1g1_2459 p)

private theorem ec41470_3400_1g1_2482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_572 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_855) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_855 (ec41470_3400_1g1_572 p) (ec41470_3400_1g1_2144 p) (ec41470_3400_1g1_2459 p)

private theorem ec41470_3400_1g1_2483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_855 (ec41470_3400_1g1_2144 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_855 (ec41470_3400_1g1_572 p) (ec41470_3400_1g1_2144 p) (ec41470_3400_1g1_2459 p)

private theorem ec41470_3400_1g1_2495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_178 p (ec41470_3400_1g1_423 p)) ec41470_3400_1g1_1715 → @Eq Real (ec41470_3400_1g1_572 p) (ec41470_3400_1g1_178 p (ec41470_3400_1g1_423 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1349 ec41470_3400_1g1_1715) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2205 p (ec41470_3400_1g1_572 p) (ec41470_3400_1g1_178 p (ec41470_3400_1g1_423 p)) ec41470_3400_1g1_1349 ec41470_3400_1g1_1715 (ec41470_3400_1g1_2481 p)

private theorem ec41470_3400_1g1_2500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_841 (ec41470_3400_1g1_2138 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_841 ec41470_3400_1g1_58 (ec41470_3400_1g1_2138 p) (ec41470_3400_1g1_2483 p)

private theorem ec41470_3400_1g1_2502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_841) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_841 ec41470_3400_1g1_58 (ec41470_3400_1g1_2138 p) (ec41470_3400_1g1_2483 p)

private theorem ec41470_3400_1g1_2504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) ec41470_3400_1g1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_841) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_841 ec41470_3400_1g1_58 (ec41470_3400_1g1_2138 p) (ec41470_3400_1g1_2483 p)

private theorem ec41470_3400_1g1_2510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_611 ec41470_3400_1g1_1261 → @Eq Real ec41470_3400_1g1_611 ec41470_3400_1g1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1336 ec41470_3400_1g1_1261) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p ec41470_3400_1g1_58 ec41470_3400_1g1_611 ec41470_3400_1g1_1336 ec41470_3400_1g1_1261 (ec41470_3400_1g1_2502 p)

private theorem ec41470_3400_1g1_2515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_1184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_830) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_830 (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_2128 p) (ec41470_3400_1g1_2500 p)

private theorem ec41470_3400_1g1_2516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_1184 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_830) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_830 (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_2128 p) (ec41470_3400_1g1_2500 p)

private theorem ec41470_3400_1g1_2518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_830 (ec41470_3400_1g1_2128 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_830 (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_2128 p) (ec41470_3400_1g1_2500 p)

private theorem ec41470_3400_1g1_2528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_572 p) ec41470_3400_1g1_1347 → @LT.lt Real Real.instLT (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_572 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1328 ec41470_3400_1g1_1347) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2197 p (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_572 p) ec41470_3400_1g1_1328 ec41470_3400_1g1_1347 (ec41470_3400_1g1_2516 p)

private theorem ec41470_3400_1g1_2535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_149 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_821) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_821 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_2123 p) (ec41470_3400_1g1_2518 p)

private theorem ec41470_3400_1g1_2539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_149 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_821) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_821 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_2123 p) (ec41470_3400_1g1_2518 p)

private theorem ec41470_3400_1g1_2540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_821 (ec41470_3400_1g1_2123 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_821 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_2123 p) (ec41470_3400_1g1_2518 p)

private theorem ec41470_3400_1g1_2547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec41470_3400_1g1_149 p))) (Nat.mul (nat_lit 300) ec41470_3400_1g1_1312) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2194 p (ec41470_3400_1g1_149 p) ec41470_3400_1g1_1312 (nat_lit 300) (ec41470_3400_1g1_2539 p)

private theorem ec41470_3400_1g1_2548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_3400_1g1_149 p)) (Nat.mul (nat_lit 3) ec41470_3400_1g1_1317) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2187 p (ec41470_3400_1g1_149 p) ec41470_3400_1g1_1317 (nat_lit 3) (ec41470_3400_1g1_2535 p)

private theorem ec41470_3400_1g1_2553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_166 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_810) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_810 (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_2121 p) (ec41470_3400_1g1_2540 p)

private theorem ec41470_3400_1g1_2556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_810 (ec41470_3400_1g1_2121 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_810 (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_2121 p) (ec41470_3400_1g1_2540 p)

private theorem ec41470_3400_1g1_2557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_166 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_810) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_810 (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_2121 p) (ec41470_3400_1g1_2540 p)

private theorem ec41470_3400_1g1_2564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_464 p) ec41470_3400_1g1_1383 → @Eq Real (ec41470_3400_1g1_464 p) (ec41470_3400_1g1_231 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1323 ec41470_3400_1g1_1383) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p (ec41470_3400_1g1_231 p) (ec41470_3400_1g1_464 p) ec41470_3400_1g1_1323 ec41470_3400_1g1_1383 (ec41470_3400_1g1_2547 p)

private theorem ec41470_3400_1g1_2570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_423 p) ec41470_3400_1g1_1368 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_423 p)) (Nat.add ec41470_3400_1g1_1305 ec41470_3400_1g1_1368) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2188 p (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_423 p) ec41470_3400_1g1_1305 ec41470_3400_1g1_1368 (ec41470_3400_1g1_2553 p)

private theorem ec41470_3400_1g1_2573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_803 (ec41470_3400_1g1_2113 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_803 (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_2113 p) (ec41470_3400_1g1_2556 p)

private theorem ec41470_3400_1g1_2575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_818 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_803) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_803 (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_2113 p) (ec41470_3400_1g1_2556 p)

private theorem ec41470_3400_1g1_2576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_818 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_803) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_803 (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_2113 p) (ec41470_3400_1g1_2556 p)

private theorem ec41470_3400_1g1_2584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_166 p)) ec41470_3400_1g1_1302 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_166 p))) (Nat.add ec41470_3400_1g1_1289 ec41470_3400_1g1_1302) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2199 p (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_166 p) ec41470_3400_1g1_1289 ec41470_3400_1g1_1302 (ec41470_3400_1g1_2575 p)

private theorem ec41470_3400_1g1_2592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_883 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_788) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_788 (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_2102 p) (ec41470_3400_1g1_2573 p)

private theorem ec41470_3400_1g1_2594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_883 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_788) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_788 (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_2102 p) (ec41470_3400_1g1_2573 p)

private theorem ec41470_3400_1g1_2595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_788 (ec41470_3400_1g1_2102 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_788 (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_2102 p) (ec41470_3400_1g1_2573 p)

private theorem ec41470_3400_1g1_2597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_464 p) (ec41470_3400_1g1_231 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1323 ec41470_3400_1g1_1383) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2564 p (ec41470_3400_1g1_2180 p ec41470_3400_1g1_899 (ec41470_3400_1g1_464 p) (ec41470_3400_1g1_2165 p) (ec41470_3400_1g1_2185 p))

private theorem ec41470_3400_1g1_2599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1323 ec41470_3400_1g1_1383) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2597 p (ec41470_3400_1g1_362 p)

private theorem ec41470_3400_1g1_2607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_162 p) ec41470_3400_1g1_1149 → @Eq Real (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_883 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1283 ec41470_3400_1g1_1149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_162 p) ec41470_3400_1g1_1283 ec41470_3400_1g1_1149 (ec41470_3400_1g1_2592 p)

private theorem ec41470_3400_1g1_2612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 87411174408191999999)) ec41470_3400_1g1_1729) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1729 Bool.false (nat_lit 87411174408191999999) (ec41470_3400_1g1_2599 p)

private theorem ec41470_3400_1g1_2613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_461 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_782) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_782 (ec41470_3400_1g1_461 p) (ec41470_3400_1g1_2094 p) (ec41470_3400_1g1_2595 p)

private theorem ec41470_3400_1g1_2616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_461 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_782) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_782 (ec41470_3400_1g1_461 p) (ec41470_3400_1g1_2094 p) (ec41470_3400_1g1_2595 p)

private theorem ec41470_3400_1g1_2618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_782 (ec41470_3400_1g1_2094 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_782 (ec41470_3400_1g1_461 p) (ec41470_3400_1g1_2094 p) (ec41470_3400_1g1_2595 p)

private theorem ec41470_3400_1g1_2624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_463 p) ec41470_3400_1g1_1013 → @Eq Real (ec41470_3400_1g1_461 p) (ec41470_3400_1g1_463 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1268 ec41470_3400_1g1_1013) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2205 p (ec41470_3400_1g1_461 p) (ec41470_3400_1g1_463 p) ec41470_3400_1g1_1268 ec41470_3400_1g1_1013 (ec41470_3400_1g1_2616 p)

private theorem ec41470_3400_1g1_2629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) ec41470_3400_1g1_611 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_772) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_772 ec41470_3400_1g1_611 (ec41470_3400_1g1_2082 p) (ec41470_3400_1g1_2618 p)

private theorem ec41470_3400_1g1_2630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_611) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_772) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_772 ec41470_3400_1g1_611 (ec41470_3400_1g1_2082 p) (ec41470_3400_1g1_2618 p)

private theorem ec41470_3400_1g1_2633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_772 (ec41470_3400_1g1_2082 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_772 ec41470_3400_1g1_611 (ec41470_3400_1g1_2082 p) (ec41470_3400_1g1_2618 p)

private theorem ec41470_3400_1g1_2641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_149 p) ec41470_3400_1g1_1317 → @LE.le Real Real.instLE ec41470_3400_1g1_611 (ec41470_3400_1g1_149 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1267 ec41470_3400_1g1_1317) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2190 p ec41470_3400_1g1_611 (ec41470_3400_1g1_149 p) ec41470_3400_1g1_1267 ec41470_3400_1g1_1317 (ec41470_3400_1g1_2630 p)

private theorem ec41470_3400_1g1_2642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_743 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_753) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_753 (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_2075 p) (ec41470_3400_1g1_2633 p)

private theorem ec41470_3400_1g1_2645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_743 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_753) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_753 (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_2075 p) (ec41470_3400_1g1_2633 p)

private theorem ec41470_3400_1g1_2647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_753 (ec41470_3400_1g1_2075 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_753 (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_2075 p) (ec41470_3400_1g1_2633 p)

private theorem ec41470_3400_1g1_2652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_423 p)) (Nat.add ec41470_3400_1g1_1305 ec41470_3400_1g1_1368) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2570 p (ec41470_3400_1g1_2430 p)

private theorem ec41470_3400_1g1_2653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_572 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1328 ec41470_3400_1g1_1347) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2528 p (ec41470_3400_1g1_2482 p)

private theorem ec41470_3400_1g1_2656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_818 p) ec41470_3400_1g1_1288 → @Eq Real (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_743 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1247 ec41470_3400_1g1_1288) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_818 p) ec41470_3400_1g1_1247 ec41470_3400_1g1_1288 (ec41470_3400_1g1_2645 p)

private theorem ec41470_3400_1g1_2664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_725 (ec41470_3400_1g1_2071 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_725 (ec41470_3400_1g1_63 p) (ec41470_3400_1g1_2071 p) (ec41470_3400_1g1_2647 p)

private theorem ec41470_3400_1g1_2665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_63 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_725) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_725 (ec41470_3400_1g1_63 p) (ec41470_3400_1g1_2071 p) (ec41470_3400_1g1_2647 p)

private theorem ec41470_3400_1g1_2666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_63 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_725) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_725 (ec41470_3400_1g1_63 p) (ec41470_3400_1g1_2071 p) (ec41470_3400_1g1_2647 p)

private theorem ec41470_3400_1g1_2673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec41470_3400_1g1_63 p))) (Nat.mul (nat_lit 995) ec41470_3400_1g1_1243) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2194 p (ec41470_3400_1g1_63 p) ec41470_3400_1g1_1243 (nat_lit 995) (ec41470_3400_1g1_2665 p)

private theorem ec41470_3400_1g1_2675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec41470_3400_1g1_63 p)) (Nat.mul (nat_lit 200) ec41470_3400_1g1_1239) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2187 p (ec41470_3400_1g1_63 p) ec41470_3400_1g1_1239 (nat_lit 200) (ec41470_3400_1g1_2666 p)

private theorem ec41470_3400_1g1_2679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_434 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_716) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_716 (ec41470_3400_1g1_434 p) (ec41470_3400_1g1_2057 p) (ec41470_3400_1g1_2664 p)

private theorem ec41470_3400_1g1_2681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_716 (ec41470_3400_1g1_2057 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_716 (ec41470_3400_1g1_434 p) (ec41470_3400_1g1_2057 p) (ec41470_3400_1g1_2664 p)

private theorem ec41470_3400_1g1_2682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_434 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_716) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_716 (ec41470_3400_1g1_434 p) (ec41470_3400_1g1_2057 p) (ec41470_3400_1g1_2664 p)

private theorem ec41470_3400_1g1_2691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_417 p) ec41470_3400_1g1_1161 → @Eq Real (ec41470_3400_1g1_417 p) (ec41470_3400_1g1_121 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1253 ec41470_3400_1g1_1161) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p (ec41470_3400_1g1_121 p) (ec41470_3400_1g1_417 p) ec41470_3400_1g1_1253 ec41470_3400_1g1_1161 (ec41470_3400_1g1_2673 p)

private theorem ec41470_3400_1g1_2695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_177 ec41470_3400_1g1_934 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_434 p) ec41470_3400_1g1_177) (Nat.add ec41470_3400_1g1_1238 ec41470_3400_1g1_934) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2188 p (ec41470_3400_1g1_434 p) ec41470_3400_1g1_177 ec41470_3400_1g1_1238 ec41470_3400_1g1_934 (ec41470_3400_1g1_2679 p)

private theorem ec41470_3400_1g1_2697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_473 p) ec41470_3400_1g1_1230 → @Eq Real (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_434 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1236 ec41470_3400_1g1_1230) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p (ec41470_3400_1g1_434 p) (ec41470_3400_1g1_473 p) ec41470_3400_1g1_1236 ec41470_3400_1g1_1230 (ec41470_3400_1g1_2682 p)

private theorem ec41470_3400_1g1_2703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_473 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_710) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_710 (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_2046 p) (ec41470_3400_1g1_2681 p)

private theorem ec41470_3400_1g1_2705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_473 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_710) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_710 (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_2046 p) (ec41470_3400_1g1_2681 p)

private theorem ec41470_3400_1g1_2706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_710 (ec41470_3400_1g1_2046 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_710 (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_2046 p) (ec41470_3400_1g1_2681 p)

private theorem ec41470_3400_1g1_2715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_63 p) ec41470_3400_1g1_1239 → @LE.le Real Real.instLE (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_63 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1228 ec41470_3400_1g1_1239) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2190 p (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_63 p) ec41470_3400_1g1_1228 ec41470_3400_1g1_1239 (ec41470_3400_1g1_2703 p)

private theorem ec41470_3400_1g1_2718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_697 (ec41470_3400_1g1_2037 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_697 (ec41470_3400_1g1_432 p) (ec41470_3400_1g1_2037 p) (ec41470_3400_1g1_2706 p)

private theorem ec41470_3400_1g1_2719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_697) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_697 (ec41470_3400_1g1_432 p) (ec41470_3400_1g1_2037 p) (ec41470_3400_1g1_2706 p)

private theorem ec41470_3400_1g1_2721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_432 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_697) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_697 (ec41470_3400_1g1_432 p) (ec41470_3400_1g1_2037 p) (ec41470_3400_1g1_2706 p)

private theorem ec41470_3400_1g1_2735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_177 ec41470_3400_1g1_934 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_432 p) ec41470_3400_1g1_177) (Nat.add ec41470_3400_1g1_1221 ec41470_3400_1g1_934) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2188 p (ec41470_3400_1g1_432 p) ec41470_3400_1g1_177 ec41470_3400_1g1_1221 ec41470_3400_1g1_934 (ec41470_3400_1g1_2719 p)

private theorem ec41470_3400_1g1_2738 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_480 p) ec41470_3400_1g1_1207 → @Eq Real (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_432 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1216 ec41470_3400_1g1_1207) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p (ec41470_3400_1g1_432 p) (ec41470_3400_1g1_480 p) ec41470_3400_1g1_1216 ec41470_3400_1g1_1207 (ec41470_3400_1g1_2721 p)

private theorem ec41470_3400_1g1_2739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_680 (ec41470_3400_1g1_2028 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_680 (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_2028 p) (ec41470_3400_1g1_2718 p)

private theorem ec41470_3400_1g1_2741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_480 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_680) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_680 (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_2028 p) (ec41470_3400_1g1_2718 p)

private theorem ec41470_3400_1g1_2744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_480 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_680) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_680 (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_2028 p) (ec41470_3400_1g1_2718 p)

private theorem ec41470_3400_1g1_2756 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_161 p) ec41470_3400_1g1_964 → @LE.le Real Real.instLE (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_161 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1206 ec41470_3400_1g1_964) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2190 p (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_161 p) ec41470_3400_1g1_1206 ec41470_3400_1g1_964 (ec41470_3400_1g1_2741 p)

private theorem ec41470_3400_1g1_2758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_99 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_673) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_673 (ec41470_3400_1g1_99 p) (ec41470_3400_1g1_2021 p) (ec41470_3400_1g1_2739 p)

private theorem ec41470_3400_1g1_2759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_99 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_673) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_673 (ec41470_3400_1g1_99 p) (ec41470_3400_1g1_2021 p) (ec41470_3400_1g1_2739 p)

private theorem ec41470_3400_1g1_2762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_673 (ec41470_3400_1g1_2021 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_673 (ec41470_3400_1g1_99 p) (ec41470_3400_1g1_2021 p) (ec41470_3400_1g1_2739 p)

private theorem ec41470_3400_1g1_2775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_99 p))) ec41470_3400_1g1_1199 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2201 p (ec41470_3400_1g1_99 p) ec41470_3400_1g1_1199 (ec41470_3400_1g1_2758 p)

private theorem ec41470_3400_1g1_2776 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_149 p) ec41470_3400_1g1_1317 → @Eq Real (ec41470_3400_1g1_99 p) (ec41470_3400_1g1_149 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1200 ec41470_3400_1g1_1317) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2205 p (ec41470_3400_1g1_99 p) (ec41470_3400_1g1_149 p) ec41470_3400_1g1_1200 ec41470_3400_1g1_1317 (ec41470_3400_1g1_2759 p)

private theorem ec41470_3400_1g1_2779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) ec41470_3400_1g1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_650) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_650 ec41470_3400_1g1_67 (ec41470_3400_1g1_2015 p) (ec41470_3400_1g1_2762 p)

private theorem ec41470_3400_1g1_2782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_650 (ec41470_3400_1g1_2015 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_650 ec41470_3400_1g1_67 (ec41470_3400_1g1_2015 p) (ec41470_3400_1g1_2762 p)

private theorem ec41470_3400_1g1_2783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_67) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_650) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_650 ec41470_3400_1g1_67 (ec41470_3400_1g1_2015 p) (ec41470_3400_1g1_2762 p)

private theorem ec41470_3400_1g1_2788 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_423 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec41470_3400_1g1_63 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1367 ec41470_3400_1g1_1254) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2450 p (ec41470_3400_1g1_2675 p)

private theorem ec41470_3400_1g1_2790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1367 ec41470_3400_1g1_1254) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2788 p (ec41470_3400_1g1_295 p).2.1

private theorem ec41470_3400_1g1_2791 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_180 p) ec41470_3400_1g1_1170 → @Eq Real (ec41470_3400_1g1_180 p) (ec41470_3400_1g1_138 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1199 ec41470_3400_1g1_1170) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p (ec41470_3400_1g1_138 p) (ec41470_3400_1g1_180 p) ec41470_3400_1g1_1199 ec41470_3400_1g1_1170 (ec41470_3400_1g1_2775 p)

private theorem ec41470_3400_1g1_2797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_120 ec41470_3400_1g1_1096 → @Eq Real ec41470_3400_1g1_67 ec41470_3400_1g1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1194 ec41470_3400_1g1_1096) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2205 p ec41470_3400_1g1_67 ec41470_3400_1g1_120 ec41470_3400_1g1_1194 ec41470_3400_1g1_1096 (ec41470_3400_1g1_2783 p)

private theorem ec41470_3400_1g1_2803 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_173 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_637) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_637 (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_2006 p) (ec41470_3400_1g1_2782 p)

private theorem ec41470_3400_1g1_2804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_637 (ec41470_3400_1g1_2006 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_637 (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_2006 p) (ec41470_3400_1g1_2782 p)

private theorem ec41470_3400_1g1_2806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_637) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_637 (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_2006 p) (ec41470_3400_1g1_2782 p)

private theorem ec41470_3400_1g1_2812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1690) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1690 Bool.false (nat_lit 2559) (ec41470_3400_1g1_2790 p)

private theorem ec41470_3400_1g1_2815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_572 p) (ec41470_3400_1g1_178 p (ec41470_3400_1g1_423 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1349 ec41470_3400_1g1_1715) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2495 p (ec41470_3400_1g1_2652 p)

private theorem ec41470_3400_1g1_2817 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1349 ec41470_3400_1g1_1715) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2815 p ((ec41470_3400_1g1_489 p).2.2.2.2.2.2.2.2.2.2.1 ((ec41470_3400_1g1_489 p).1 (ec41470_3400_1g1_1343 p) ((ec41470_3400_1g1_295 p).1 (ec41470_3400_1g1_720 p))))

private theorem ec41470_3400_1g1_2820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec41470_3400_1g1_611 ec41470_3400_1g1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1336 ec41470_3400_1g1_1261) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2510 p (ec41470_3400_1g1_2629 p)

private theorem ec41470_3400_1g1_2822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1336 ec41470_3400_1g1_1261) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2820 p ec41470_3400_1g1_823

private theorem ec41470_3400_1g1_2829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_67 ec41470_3400_1g1_1189 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_173 p) ec41470_3400_1g1_67) (Nat.add ec41470_3400_1g1_1181 ec41470_3400_1g1_1189) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2188 p (ec41470_3400_1g1_173 p) ec41470_3400_1g1_67 ec41470_3400_1g1_1181 ec41470_3400_1g1_1189 (ec41470_3400_1g1_2803 p)

private theorem ec41470_3400_1g1_2830 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_461 p) ec41470_3400_1g1_1270 → @Eq Real (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_461 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1183 ec41470_3400_1g1_1270) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2205 p (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_461 p) ec41470_3400_1g1_1183 ec41470_3400_1g1_1270 (ec41470_3400_1g1_2806 p)

private theorem ec41470_3400_1g1_2835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_166 p))) (Nat.add ec41470_3400_1g1_1289 ec41470_3400_1g1_1302) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2584 p (ec41470_3400_1g1_2557 p)

private theorem ec41470_3400_1g1_2839 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_621 (ec41470_3400_1g1_1997 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_621 (ec41470_3400_1g1_180 p) (ec41470_3400_1g1_1997 p) (ec41470_3400_1g1_2804 p)

private theorem ec41470_3400_1g1_2840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_180 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_621) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_621 (ec41470_3400_1g1_180 p) (ec41470_3400_1g1_1997 p) (ec41470_3400_1g1_2804 p)

private theorem ec41470_3400_1g1_2841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_180 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_621) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_621 (ec41470_3400_1g1_180 p) (ec41470_3400_1g1_1997 p) (ec41470_3400_1g1_2804 p)

private theorem ec41470_3400_1g1_2846 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1889) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1889 Bool.false (nat_lit 2559) (ec41470_3400_1g1_2817 p)

private theorem ec41470_3400_1g1_2848 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 26223352322457599989759)) ec41470_3400_1g1_1684) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1684 Bool.false (nat_lit 26223352322457599989759) (ec41470_3400_1g1_2822 p)

private theorem ec41470_3400_1g1_2853 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_428 p) ec41470_3400_1g1_1101 → @Eq Real (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_180 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1169 ec41470_3400_1g1_1101) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p (ec41470_3400_1g1_180 p) (ec41470_3400_1g1_428 p) ec41470_3400_1g1_1169 ec41470_3400_1g1_1101 (ec41470_3400_1g1_2840 p)

private theorem ec41470_3400_1g1_2858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_883 p) ec41470_3400_1g1_1281 → @Eq Real (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_859 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1682 ec41470_3400_1g1_1281) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p (ec41470_3400_1g1_859 p) (ec41470_3400_1g1_883 p) ec41470_3400_1g1_1682 ec41470_3400_1g1_1281 (ec41470_3400_1g1_2835 p)

private theorem ec41470_3400_1g1_2861 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_604) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_604 (ec41470_3400_1g1_417 p) (ec41470_3400_1g1_1983 p) (ec41470_3400_1g1_2839 p)

private theorem ec41470_3400_1g1_2862 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_604 (ec41470_3400_1g1_1983 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_604 (ec41470_3400_1g1_417 p) (ec41470_3400_1g1_1983 p) (ec41470_3400_1g1_2839 p)

private theorem ec41470_3400_1g1_2865 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_417 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_604) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_604 (ec41470_3400_1g1_417 p) (ec41470_3400_1g1_1983 p) (ec41470_3400_1g1_2839 p)

private theorem ec41470_3400_1g1_2872 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1795 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1893 ec41470_3400_1g1_1795) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1893 ec41470_3400_1g1_1795 Bool.false Bool.false (ec41470_3400_1g1_2846 p)

private theorem ec41470_3400_1g1_2873 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1955 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1686 ec41470_3400_1g1_1955) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1686 ec41470_3400_1g1_1955 Bool.false Bool.false (ec41470_3400_1g1_2848 p)

private theorem ec41470_3400_1g1_2879 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_587 (ec41470_3400_1g1_1976 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_587 (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_1976 p) (ec41470_3400_1g1_2862 p)

private theorem ec41470_3400_1g1_2882 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_162 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_587) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_587 (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_1976 p) (ec41470_3400_1g1_2862 p)

private theorem ec41470_3400_1g1_2883 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_162 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_587) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_587 (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_1976 p) (ec41470_3400_1g1_2862 p)

private theorem ec41470_3400_1g1_2887 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec41470_3400_1g1_611 (ec41470_3400_1g1_149 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1267 ec41470_3400_1g1_1317) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2641 p (ec41470_3400_1g1_2535 p)

private theorem ec41470_3400_1g1_2892 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1267 ec41470_3400_1g1_1317) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2887 p (ec41470_3400_1g1_2091 p)

private theorem ec41470_3400_1g1_2894 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_417 p)) ec41470_3400_1g1_1164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_417 p))) (Nat.add ec41470_3400_1g1_1145 ec41470_3400_1g1_1164) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2199 p (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_417 p) ec41470_3400_1g1_1145 ec41470_3400_1g1_1164 (ec41470_3400_1g1_2883 p)

private theorem ec41470_3400_1g1_2895 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_568 (ec41470_3400_1g1_1958 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_568 (ec41470_3400_1g1_467 p) (ec41470_3400_1g1_1958 p) (ec41470_3400_1g1_2879 p)

private theorem ec41470_3400_1g1_2896 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_568) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_568 (ec41470_3400_1g1_467 p) (ec41470_3400_1g1_1958 p) (ec41470_3400_1g1_2879 p)

private theorem ec41470_3400_1g1_2899 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_467 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_568) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_568 (ec41470_3400_1g1_467 p) (ec41470_3400_1g1_1958 p) (ec41470_3400_1g1_2879 p)

private theorem ec41470_3400_1g1_2906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 26223352322457599989759)) ec41470_3400_1g1_1671) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1671 Bool.false (nat_lit 26223352322457599989759) (ec41470_3400_1g1_2892 p)

private theorem ec41470_3400_1g1_2910 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_467 p))) ec41470_3400_1g1_1141 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2201 p (ec41470_3400_1g1_467 p) ec41470_3400_1g1_1141 (ec41470_3400_1g1_2899 p)

private theorem ec41470_3400_1g1_2912 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_214 p) ec41470_3400_1g1_1329 → @Eq Real (ec41470_3400_1g1_467 p) (ec41470_3400_1g1_214 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1137 ec41470_3400_1g1_1329) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2205 p (ec41470_3400_1g1_467 p) (ec41470_3400_1g1_214 p) ec41470_3400_1g1_1137 ec41470_3400_1g1_1329 (ec41470_3400_1g1_2896 p)

private theorem ec41470_3400_1g1_2916 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_553 (ec41470_3400_1g1_1945 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_553 (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_1945 p) (ec41470_3400_1g1_2895 p)

private theorem ec41470_3400_1g1_2918 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_578 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_553) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_553 (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_1945 p) (ec41470_3400_1g1_2895 p)

private theorem ec41470_3400_1g1_2919 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_578 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_553) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_553 (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_1945 p) (ec41470_3400_1g1_2895 p)

private theorem ec41470_3400_1g1_2926 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1509 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1681 ec41470_3400_1g1_1509) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1681 ec41470_3400_1g1_1509 Bool.false Bool.false (ec41470_3400_1g1_2906 p)

private theorem ec41470_3400_1g1_2930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_504 p) ec41470_3400_1g1_1061 → @Eq Real (ec41470_3400_1g1_504 p) (ec41470_3400_1g1_469 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1141 ec41470_3400_1g1_1061) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p (ec41470_3400_1g1_469 p) (ec41470_3400_1g1_504 p) ec41470_3400_1g1_1141 ec41470_3400_1g1_1061 (ec41470_3400_1g1_2910 p)

private theorem ec41470_3400_1g1_2931 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_578 p))) ec41470_3400_1g1_1130 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2201 p (ec41470_3400_1g1_578 p) ec41470_3400_1g1_1130 (ec41470_3400_1g1_2919 p)

private theorem ec41470_3400_1g1_2934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_304 p) ec41470_3400_1g1_1561 → @Eq Real (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_304 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1127 ec41470_3400_1g1_1561) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2205 p (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_304 p) ec41470_3400_1g1_1127 ec41470_3400_1g1_1561 (ec41470_3400_1g1_2918 p)

private theorem ec41470_3400_1g1_2940 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_531 (ec41470_3400_1g1_1925 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_531 (ec41470_3400_1g1_576 p) (ec41470_3400_1g1_1925 p) (ec41470_3400_1g1_2916 p)

private theorem ec41470_3400_1g1_2942 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_576 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_531) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_531 (ec41470_3400_1g1_576 p) (ec41470_3400_1g1_1925 p) (ec41470_3400_1g1_2916 p)

private theorem ec41470_3400_1g1_2943 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_576 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_531) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_531 (ec41470_3400_1g1_576 p) (ec41470_3400_1g1_1925 p) (ec41470_3400_1g1_2916 p)

private theorem ec41470_3400_1g1_2951 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_607 p) ec41470_3400_1g1_1057 → @Eq Real (ec41470_3400_1g1_607 p) (ec41470_3400_1g1_586 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1130 ec41470_3400_1g1_1057) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p (ec41470_3400_1g1_586 p) (ec41470_3400_1g1_607 p) ec41470_3400_1g1_1130 ec41470_3400_1g1_1057 (ec41470_3400_1g1_2931 p)

private theorem ec41470_3400_1g1_2955 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_428 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_509) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_509 (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_1907 p) (ec41470_3400_1g1_2940 p)

private theorem ec41470_3400_1g1_2956 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_509 (ec41470_3400_1g1_1907 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_509 (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_1907 p) (ec41470_3400_1g1_2940 p)

private theorem ec41470_3400_1g1_2959 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_428 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_509) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_509 (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_1907 p) (ec41470_3400_1g1_2940 p)

private theorem ec41470_3400_1g1_2966 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_743 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1247 ec41470_3400_1g1_1288) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2656 p (ec41470_3400_1g1_2576 p)

private theorem ec41470_3400_1g1_2972 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1247 ec41470_3400_1g1_1288) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2966 p (ec41470_3400_1g1_2098 p)

private theorem ec41470_3400_1g1_2973 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_576 p)) ec41470_3400_1g1_1113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_576 p))) (Nat.add ec41470_3400_1g1_1105 ec41470_3400_1g1_1113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2199 p (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_576 p) ec41470_3400_1g1_1105 ec41470_3400_1g1_1113 (ec41470_3400_1g1_2959 p)

private theorem ec41470_3400_1g1_2977 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_474) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_474 ec41470_3400_1g1_65 (ec41470_3400_1g1_1894 p) (ec41470_3400_1g1_2956 p)

private theorem ec41470_3400_1g1_2978 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_474 (ec41470_3400_1g1_1894 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_474 ec41470_3400_1g1_65 (ec41470_3400_1g1_1894 p) (ec41470_3400_1g1_2956 p)

private theorem ec41470_3400_1g1_2980 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) ec41470_3400_1g1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_474) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_474 ec41470_3400_1g1_65 (ec41470_3400_1g1_1894 p) (ec41470_3400_1g1_2956 p)

private theorem ec41470_3400_1g1_2993 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1655) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1655 Bool.false (nat_lit 2559) (ec41470_3400_1g1_2972 p)

private theorem ec41470_3400_1g1_2996 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_3400_1g1_65)) (Nat.mul (nat_lit 10) ec41470_3400_1g1_1091) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2194 p ec41470_3400_1g1_65 ec41470_3400_1g1_1091 (nat_lit 10) (ec41470_3400_1g1_2977 p)

private theorem ec41470_3400_1g1_2997 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3400_1g1_65) (Nat.mul (nat_lit 256) ec41470_3400_1g1_1089) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2187 p ec41470_3400_1g1_65 ec41470_3400_1g1_1089 (nat_lit 256) (ec41470_3400_1g1_2980 p)

private theorem ec41470_3400_1g1_3000 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_437 (ec41470_3400_1g1_1871 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_437 ec41470_3400_1g1_61 (ec41470_3400_1g1_1871 p) (ec41470_3400_1g1_2978 p)

private theorem ec41470_3400_1g1_3001 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_437) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_437 ec41470_3400_1g1_61 (ec41470_3400_1g1_1871 p) (ec41470_3400_1g1_2978 p)

private theorem ec41470_3400_1g1_3003 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) ec41470_3400_1g1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_437) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_437 ec41470_3400_1g1_61 (ec41470_3400_1g1_1871 p) (ec41470_3400_1g1_2978 p)

private theorem ec41470_3400_1g1_3019 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_54 ec41470_3400_1g1_1374 → @Eq Real ec41470_3400_1g1_54 ec41470_3400_1g1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1107 ec41470_3400_1g1_1374) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p ec41470_3400_1g1_116 ec41470_3400_1g1_54 ec41470_3400_1g1_1107 ec41470_3400_1g1_1374 (ec41470_3400_1g1_2996 p)

private theorem ec41470_3400_1g1_3020 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec41470_3400_1g1_61) (Nat.mul (nat_lit 3) ec41470_3400_1g1_1081) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2212 p (nat_lit 3) (ec41470_3400_1g1_3003 p)

private theorem ec41470_3400_1g1_3024 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec41470_3400_1g1_61) (Nat.mul (nat_lit 1) ec41470_3400_1g1_1081) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2212 p (nat_lit 1) (ec41470_3400_1g1_3003 p)

private theorem ec41470_3400_1g1_3025 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_3400_1g1_61)) (Nat.mul (nat_lit 10) ec41470_3400_1g1_1082) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2194 p ec41470_3400_1g1_61 ec41470_3400_1g1_1082 (nat_lit 10) (ec41470_3400_1g1_3001 p)

private theorem ec41470_3400_1g1_3030 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_426 (ec41470_3400_1g1_1844 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_426 (ec41470_3400_1g1_504 p) (ec41470_3400_1g1_1844 p) (ec41470_3400_1g1_3000 p)

private theorem ec41470_3400_1g1_3031 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_504 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_426) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_426 (ec41470_3400_1g1_504 p) (ec41470_3400_1g1_1844 p) (ec41470_3400_1g1_3000 p)

private theorem ec41470_3400_1g1_3032 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_504 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_426) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_426 (ec41470_3400_1g1_504 p) (ec41470_3400_1g1_1844 p) (ec41470_3400_1g1_3000 p)

private theorem ec41470_3400_1g1_3047 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_57 ec41470_3400_1g1_955 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1g1_129 ec41470_3400_1g1_57) (Nat.add ec41470_3400_1g1_1087 ec41470_3400_1g1_955) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2188 p ec41470_3400_1g1_129 ec41470_3400_1g1_57 ec41470_3400_1g1_1087 ec41470_3400_1g1_955 (ec41470_3400_1g1_3024 p)

private theorem ec41470_3400_1g1_3048 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_54) ec41470_3400_1g1_1378 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1g1_139 ec41470_3400_1g1_54)) (Nat.add ec41470_3400_1g1_1093 ec41470_3400_1g1_1378) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2199 p ec41470_3400_1g1_139 ec41470_3400_1g1_54 ec41470_3400_1g1_1093 ec41470_3400_1g1_1378 (ec41470_3400_1g1_3025 p)

private theorem ec41470_3400_1g1_3050 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_607 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_384) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_384 (ec41470_3400_1g1_607 p) (ec41470_3400_1g1_1763 p) (ec41470_3400_1g1_3030 p)

private theorem ec41470_3400_1g1_3052 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_384 (ec41470_3400_1g1_1763 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_384 (ec41470_3400_1g1_607 p) (ec41470_3400_1g1_1763 p) (ec41470_3400_1g1_3030 p)

private theorem ec41470_3400_1g1_3053 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_607 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_384) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_384 (ec41470_3400_1g1_607 p) (ec41470_3400_1g1_1763 p) (ec41470_3400_1g1_3030 p)

private theorem ec41470_3400_1g1_3062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_99 p) (ec41470_3400_1g1_149 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1200 ec41470_3400_1g1_1317) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2776 p (ec41470_3400_1g1_2535 p)

private theorem ec41470_3400_1g1_3064 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1200 ec41470_3400_1g1_1317) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3062 p (ec41470_3400_1g1_359 p)

private theorem ec41470_3400_1g1_3070 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_764 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_366) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_366 (ec41470_3400_1g1_764 p) (ec41470_3400_1g1_1594 p) (ec41470_3400_1g1_3052 p)

private theorem ec41470_3400_1g1_3072 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_764 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_366) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_366 (ec41470_3400_1g1_764 p) (ec41470_3400_1g1_1594 p) (ec41470_3400_1g1_3052 p)

private theorem ec41470_3400_1g1_3074 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_366 (ec41470_3400_1g1_1594 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_366 (ec41470_3400_1g1_764 p) (ec41470_3400_1g1_1594 p) (ec41470_3400_1g1_3052 p)

private theorem ec41470_3400_1g1_3081 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1637) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1637 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3064 p)

private theorem ec41470_3400_1g1_3084 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_1025 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_355) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_355 (ec41470_3400_1g1_1025 p) (ec41470_3400_1g1_1315 p) (ec41470_3400_1g1_3074 p)

private theorem ec41470_3400_1g1_3087 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_1025 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_355) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_355 (ec41470_3400_1g1_1025 p) (ec41470_3400_1g1_1315 p) (ec41470_3400_1g1_3074 p)

private theorem ec41470_3400_1g1_3088 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_355 (ec41470_3400_1g1_1315 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_355 (ec41470_3400_1g1_1025 p) (ec41470_3400_1g1_1315 p) (ec41470_3400_1g1_3074 p)

private theorem ec41470_3400_1g1_3089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_607 p)) ec41470_3400_1g1_1052 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_764 p) (ec41470_3400_1g1_607 p))) (Nat.add ec41470_3400_1g1_1045 ec41470_3400_1g1_1052) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2199 p (ec41470_3400_1g1_764 p) (ec41470_3400_1g1_607 p) ec41470_3400_1g1_1045 ec41470_3400_1g1_1052 (ec41470_3400_1g1_3072 p)

private theorem ec41470_3400_1g1_3100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_463 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_313) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_313 (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_1123 p) (ec41470_3400_1g1_3088 p)

private theorem ec41470_3400_1g1_3101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_463 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_313) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_313 (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_1123 p) (ec41470_3400_1g1_3088 p)

private theorem ec41470_3400_1g1_3102 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_313 (ec41470_3400_1g1_1123 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_313 (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_1123 p) (ec41470_3400_1g1_3088 p)

private theorem ec41470_3400_1g1_3103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_60) ec41470_3400_1g1_1360 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_1025 p) ec41470_3400_1g1_60)) (Nat.add ec41470_3400_1g1_1029 ec41470_3400_1g1_1360) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2199 p (ec41470_3400_1g1_1025 p) ec41470_3400_1g1_60 ec41470_3400_1g1_1029 ec41470_3400_1g1_1360 (ec41470_3400_1g1_3084 p)

private theorem ec41470_3400_1g1_3109 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec41470_3400_1g1_54 ec41470_3400_1g1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1107 ec41470_3400_1g1_1374) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3019 p (ec41470_3400_1g1_2375 p)

private theorem ec41470_3400_1g1_3111 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1107 ec41470_3400_1g1_1374) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3109 p ec41470_3400_1g1_179

private theorem ec41470_3400_1g1_3117 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_265) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_265 ec41470_3400_1g1_420 (ec41470_3400_1g1_893 p) (ec41470_3400_1g1_3102 p)

private theorem ec41470_3400_1g1_3118 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_265 (ec41470_3400_1g1_893 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_265 ec41470_3400_1g1_420 (ec41470_3400_1g1_893 p) (ec41470_3400_1g1_3102 p)

private theorem ec41470_3400_1g1_3121 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) ec41470_3400_1g1_420 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_265) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_265 ec41470_3400_1g1_420 (ec41470_3400_1g1_893 p) (ec41470_3400_1g1_3102 p)

private theorem ec41470_3400_1g1_3123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_504 p)) ec41470_3400_1g1_1065 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_504 p))) (Nat.add ec41470_3400_1g1_1020 ec41470_3400_1g1_1065) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2199 p (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_504 p) ec41470_3400_1g1_1020 ec41470_3400_1g1_1065 (ec41470_3400_1g1_3101 p)

private theorem ec41470_3400_1g1_3129 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 26223352322457599989759)) ec41470_3400_1g1_1627) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1627 Bool.false (nat_lit 26223352322457599989759) (ec41470_3400_1g1_3111 p)

private theorem ec41470_3400_1g1_3131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1g1_139 ec41470_3400_1g1_54)) (Nat.add ec41470_3400_1g1_1093 ec41470_3400_1g1_1378) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3048 p (ec41470_3400_1g1_2374 p)

private theorem ec41470_3400_1g1_3140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_161 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_201) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_201 (ec41470_3400_1g1_161 p) (ec41470_3400_1g1_795 p) (ec41470_3400_1g1_3118 p)

private theorem ec41470_3400_1g1_3142 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_201 (ec41470_3400_1g1_795 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_201 (ec41470_3400_1g1_161 p) (ec41470_3400_1g1_795 p) (ec41470_3400_1g1_3118 p)

private theorem ec41470_3400_1g1_3143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_161 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_201) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_201 (ec41470_3400_1g1_161 p) (ec41470_3400_1g1_795 p) (ec41470_3400_1g1_3118 p)

private theorem ec41470_3400_1g1_3145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_3400_1g1_420) (Nat.mul (nat_lit 100) ec41470_3400_1g1_996) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2215 p (nat_lit 100) (ec41470_3400_1g1_3121 p)

private theorem ec41470_3400_1g1_3147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec41470_3400_1g1_420) (Nat.mul (nat_lit 406) ec41470_3400_1g1_996) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2215 p (nat_lit 406) (ec41470_3400_1g1_3121 p)

private theorem ec41470_3400_1g1_3149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_3400_1g1_420)) (Nat.mul (nat_lit 594) ec41470_3400_1g1_1001) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2194 p ec41470_3400_1g1_420 ec41470_3400_1g1_1001 (nat_lit 594) (ec41470_3400_1g1_3117 p)

private theorem ec41470_3400_1g1_3151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_61 ec41470_3400_1g1_1081 → @Eq Real ec41470_3400_1g1_61 ec41470_3400_1g1_420 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1001 ec41470_3400_1g1_1081) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p ec41470_3400_1g1_420 ec41470_3400_1g1_61 ec41470_3400_1g1_1001 ec41470_3400_1g1_1081 (ec41470_3400_1g1_3117 p)

private theorem ec41470_3400_1g1_3157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1658 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1633 ec41470_3400_1g1_1658) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1633 ec41470_3400_1g1_1658 Bool.false Bool.false (ec41470_3400_1g1_3129 p)

private theorem ec41470_3400_1g1_3158 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_58 ec41470_3400_1g1_1333 → @Eq Real ec41470_3400_1g1_58 ec41470_3400_1g1_258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1616 ec41470_3400_1g1_1333) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p ec41470_3400_1g1_258 ec41470_3400_1g1_58 ec41470_3400_1g1_1616 ec41470_3400_1g1_1333 (ec41470_3400_1g1_3131 p)

private theorem ec41470_3400_1g1_3161 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) ec41470_3400_1g1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_148) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_148 ec41470_3400_1g1_57 (ec41470_3400_1g1_709 p) (ec41470_3400_1g1_3142 p)

private theorem ec41470_3400_1g1_3162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_148) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_148 ec41470_3400_1g1_57 (ec41470_3400_1g1_709 p) (ec41470_3400_1g1_3142 p)

private theorem ec41470_3400_1g1_3165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_148 (ec41470_3400_1g1_709 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_148 ec41470_3400_1g1_57 (ec41470_3400_1g1_709 p) (ec41470_3400_1g1_3142 p)

private theorem ec41470_3400_1g1_3167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec41470_3400_1g1_161 p))) (Nat.mul (nat_lit 10000) ec41470_3400_1g1_967) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2194 p (ec41470_3400_1g1_161 p) ec41470_3400_1g1_967 (nat_lit 10000) (ec41470_3400_1g1_3143 p)

private theorem ec41470_3400_1g1_3172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_128 ec41470_3400_1g1_1111 → @LE.le Real Real.instLE ec41470_3400_1g1_444 ec41470_3400_1g1_128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1009 ec41470_3400_1g1_1111) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2190 p ec41470_3400_1g1_444 ec41470_3400_1g1_128 ec41470_3400_1g1_1009 ec41470_3400_1g1_1111 (ec41470_3400_1g1_3149 p)

private theorem ec41470_3400_1g1_3181 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_98 ec41470_3400_1g1_413 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_98 (ec41470_3400_1g1_466 p) ec41470_3400_1g1_413 (ec41470_3400_1g1_3165 p)

private theorem ec41470_3400_1g1_3183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_98 (ec41470_3400_1g1_466 p) ec41470_3400_1g1_413 (ec41470_3400_1g1_3165 p)

private theorem ec41470_3400_1g1_3184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (ec41470_3400_1g1_466 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_98 (ec41470_3400_1g1_466 p) ec41470_3400_1g1_413 (ec41470_3400_1g1_3165 p)

private theorem ec41470_3400_1g1_3186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3400_1g1_57)) (Nat.mul (nat_lit 256) ec41470_3400_1g1_953) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2194 p ec41470_3400_1g1_57 ec41470_3400_1g1_953 (nat_lit 256) (ec41470_3400_1g1_3162 p)

private theorem ec41470_3400_1g1_3189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_466 p) ec41470_3400_1g1_937 → @Eq Real (ec41470_3400_1g1_466 p) (ec41470_3400_1g1_210 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_991 ec41470_3400_1g1_937) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p (ec41470_3400_1g1_210 p) (ec41470_3400_1g1_466 p) ec41470_3400_1g1_991 ec41470_3400_1g1_937 (ec41470_3400_1g1_3167 p)

private theorem ec41470_3400_1g1_3196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_63 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1228 ec41470_3400_1g1_1239) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2715 p (ec41470_3400_1g1_2666 p)

private theorem ec41470_3400_1g1_3199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1228 ec41470_3400_1g1_1239) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3196 p (ec41470_3400_1g1_722 p)

private theorem ec41470_3400_1g1_3208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p) ec41470_3400_1g1_31 ec41470_3400_1g1_213 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2182 p ec41470_3400_1g1_31 ec41470_3400_1g1_124 ec41470_3400_1g1_213 (ec41470_3400_1g1_3181 p)

private theorem ec41470_3400_1g1_3209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 ec41470_3400_1g1_31) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p ec41470_3400_1g1_31 ec41470_3400_1g1_124 ec41470_3400_1g1_213 (ec41470_3400_1g1_3181 p)

private theorem ec41470_3400_1g1_3210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) ec41470_3400_1g1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 ec41470_3400_1g1_31) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p ec41470_3400_1g1_31 ec41470_3400_1g1_124 ec41470_3400_1g1_213 (ec41470_3400_1g1_3181 p)

private theorem ec41470_3400_1g1_3215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1g1_466 p))) (Nat.mul (nat_lit 65536) ec41470_3400_1g1_936) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2194 p (ec41470_3400_1g1_466 p) ec41470_3400_1g1_936 (nat_lit 65536) (ec41470_3400_1g1_3183 p)

private theorem ec41470_3400_1g1_3216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_443 ec41470_3400_1g1_1010 → @LE.le Real Real.instLE ec41470_3400_1g1_114 ec41470_3400_1g1_443 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_968 ec41470_3400_1g1_1010) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2190 p ec41470_3400_1g1_114 ec41470_3400_1g1_443 ec41470_3400_1g1_968 ec41470_3400_1g1_1010 (ec41470_3400_1g1_3186 p)

private theorem ec41470_3400_1g1_3227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2035199)) ec41470_3400_1g1_1614) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1614 Bool.false (nat_lit 2035199) (ec41470_3400_1g1_3199 p)

private theorem ec41470_3400_1g1_3233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_434 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1236 ec41470_3400_1g1_1230) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2697 p (ec41470_3400_1g1_2705 p)

private theorem ec41470_3400_1g1_3235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1236 ec41470_3400_1g1_1230) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3233 p (ec41470_3400_1g1_454 p)

private theorem ec41470_3400_1g1_3237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_903 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2178 p (nat_lit 1) ec41470_3400_1g1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8403704860411175970884532)) (ec41470_3400_1g1_3208 p)

private theorem ec41470_3400_1g1_3239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8403704860411175970884532) ec41470_3400_1g1_903 (ec41470_3400_1g1_2173 p)) ec41470_3400_1g1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_903 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2180 p (nat_lit 1) ec41470_3400_1g1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8403704860411175970884532)) (ec41470_3400_1g1_3208 p)

private theorem ec41470_3400_1g1_3242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_3400_1g1_124) (Nat.mul (nat_lit 1048576) ec41470_3400_1g1_926) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2187 p ec41470_3400_1g1_124 ec41470_3400_1g1_926 (nat_lit 1048576) (ec41470_3400_1g1_3210 p)

private theorem ec41470_3400_1g1_3243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_3400_1g1_124)) (Nat.mul (nat_lit 69) ec41470_3400_1g1_919) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2194 p ec41470_3400_1g1_124 ec41470_3400_1g1_919 (nat_lit 69) (ec41470_3400_1g1_3209 p)

private theorem ec41470_3400_1g1_3245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_555 p) ec41470_3400_1g1_1506 → @LT.lt Real Real.instLT (ec41470_3400_1g1_482 p) (ec41470_3400_1g1_555 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_951 ec41470_3400_1g1_1506) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2197 p (ec41470_3400_1g1_482 p) (ec41470_3400_1g1_555 p) ec41470_3400_1g1_951 ec41470_3400_1g1_1506 (ec41470_3400_1g1_3215 p)

private theorem ec41470_3400_1g1_3249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_467 p) (ec41470_3400_1g1_214 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1137 ec41470_3400_1g1_1329) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2912 p (ec41470_3400_1g1_2548 p)

private theorem ec41470_3400_1g1_3252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1137 ec41470_3400_1g1_1329) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3249 p (ec41470_3400_1g1_363 p)

private theorem ec41470_3400_1g1_3258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_859 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1682 ec41470_3400_1g1_1281) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2858 p (ec41470_3400_1g1_2594 p)

private theorem ec41470_3400_1g1_3265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_461 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1183 ec41470_3400_1g1_1270) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2830 p (ec41470_3400_1g1_2613 p)

private theorem ec41470_3400_1g1_3268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1183 ec41470_3400_1g1_1270) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3265 p (ec41470_3400_1g1_777 p)

private theorem ec41470_3400_1g1_3269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1835 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1629 ec41470_3400_1g1_1835) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1629 ec41470_3400_1g1_1835 Bool.false Bool.true (ec41470_3400_1g1_3227 p)

private theorem ec41470_3400_1g1_3279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1g1_124 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add (nat_lit 0) ec41470_3400_1g1_926) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2197 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1g1_124 (nat_lit 0) ec41470_3400_1g1_926 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1g1_2176 p)) (ec41470_3400_1g1_3210 p)

private theorem ec41470_3400_1g1_3282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_56)) ec41470_3400_1g1_914 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2201 p ec41470_3400_1g1_56 ec41470_3400_1g1_914 (ec41470_3400_1g1_3239 p)

private theorem ec41470_3400_1g1_3284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add (nat_lit 0) ec41470_3400_1g1_926) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3279 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec41470_3400_1g1_3285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2035199)) ec41470_3400_1g1_1605) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1605 Bool.false (nat_lit 2035199) (ec41470_3400_1g1_3235 p)

private theorem ec41470_3400_1g1_3287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_286 ec41470_3400_1g1_1446 → @Eq Real ec41470_3400_1g1_56 ec41470_3400_1g1_286 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_916 ec41470_3400_1g1_1446) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2205 p ec41470_3400_1g1_56 ec41470_3400_1g1_286 ec41470_3400_1g1_916 ec41470_3400_1g1_1446 (ec41470_3400_1g1_3237 p)

private theorem ec41470_3400_1g1_3290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_441 ec41470_3400_1g1_1012 → @LT.lt Real Real.instLT ec41470_3400_1g1_174 ec41470_3400_1g1_441 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_940 ec41470_3400_1g1_1012) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2197 p ec41470_3400_1g1_174 ec41470_3400_1g1_441 ec41470_3400_1g1_940 ec41470_3400_1g1_1012 (ec41470_3400_1g1_3243 p)

private theorem ec41470_3400_1g1_3292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1611) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1611 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3252 p)

private theorem ec41470_3400_1g1_3296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1682 ec41470_3400_1g1_1281) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3258 p (ec41470_3400_1g1_2263 p)

private theorem ec41470_3400_1g1_3299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1604) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1604 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3268 p)

private theorem ec41470_3400_1g1_3309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 599382520313638865880332)) ec41470_3400_1g1_939) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_939 Bool.true (nat_lit 599382520313638865880332) (ec41470_3400_1g1_3284 p)

private theorem ec41470_3400_1g1_3312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_60 ec41470_3400_1g1_1361 → @Eq Real ec41470_3400_1g1_60 ec41470_3400_1g1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_914 ec41470_3400_1g1_1361) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p ec41470_3400_1g1_88 ec41470_3400_1g1_60 ec41470_3400_1g1_914 ec41470_3400_1g1_1361 (ec41470_3400_1g1_3282 p)

private theorem ec41470_3400_1g1_3315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1930 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1622 ec41470_3400_1g1_1930) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1622 ec41470_3400_1g1_1930 Bool.false Bool.false (ec41470_3400_1g1_3285 p)

private theorem ec41470_3400_1g1_3317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_1025 p) ec41470_3400_1g1_60)) (Nat.add ec41470_3400_1g1_1029 ec41470_3400_1g1_1360) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3103 p (ec41470_3400_1g1_2456 p)

private theorem ec41470_3400_1g1_3319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1909 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1621 ec41470_3400_1g1_1909) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1621 ec41470_3400_1g1_1909 Bool.false Bool.false (ec41470_3400_1g1_3292 p)

private theorem ec41470_3400_1g1_3321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1867) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1867 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3296 p)

private theorem ec41470_3400_1g1_3324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1592 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1613 ec41470_3400_1g1_1592) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1613 ec41470_3400_1g1_1592 Bool.false Bool.false (ec41470_3400_1g1_3299 p)

private theorem ec41470_3400_1g1_3325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_883 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1283 ec41470_3400_1g1_1149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2607 p (ec41470_3400_1g1_2882 p)

private theorem ec41470_3400_1g1_3327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1283 ec41470_3400_1g1_1149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3325 p (ec41470_3400_1g1_930 p)

private theorem ec41470_3400_1g1_3342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_1184 p) ec41470_3400_1g1_1320 → @Eq Real (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_1047 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1573 ec41470_3400_1g1_1320) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p (ec41470_3400_1g1_1047 p) (ec41470_3400_1g1_1184 p) ec41470_3400_1g1_1573 ec41470_3400_1g1_1320 (ec41470_3400_1g1_3317 p)

private theorem ec41470_3400_1g1_3345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1588) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1588 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3327 p)

private theorem ec41470_3400_1g1_3356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1993 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1873 ec41470_3400_1g1_1993) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1873 ec41470_3400_1g1_1993 Bool.false Bool.false (ec41470_3400_1g1_3321 p)

private theorem ec41470_3400_1g1_3366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1644 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1598 ec41470_3400_1g1_1644) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1598 ec41470_3400_1g1_1644 Bool.false Bool.false (ec41470_3400_1g1_3345 p)

private theorem ec41470_3400_1g1_3374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_432 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1216 ec41470_3400_1g1_1207) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2738 p (ec41470_3400_1g1_2744 p)

private theorem ec41470_3400_1g1_3376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1216 ec41470_3400_1g1_1207) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3374 p (ec41470_3400_1g1_455 p)

private theorem ec41470_3400_1g1_3389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 1333788671999999)) ec41470_3400_1g1_1582) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1582 Bool.false (nat_lit 1333788671999999) (ec41470_3400_1g1_3376 p)

private theorem ec41470_3400_1g1_3416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec41470_3400_1g1_58 ec41470_3400_1g1_258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1616 ec41470_3400_1g1_1333) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3158 p (ec41470_3400_1g1_2504 p)

private theorem ec41470_3400_1g1_3418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1616 ec41470_3400_1g1_1333) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3416 p ec41470_3400_1g1_290

private theorem ec41470_3400_1g1_3421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_417 p) (ec41470_3400_1g1_121 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1253 ec41470_3400_1g1_1161) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2691 p (ec41470_3400_1g1_2861 p)

private theorem ec41470_3400_1g1_3423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1253 ec41470_3400_1g1_1161) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3421 p (ec41470_3400_1g1_332 p)

private theorem ec41470_3400_1g1_3435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1579) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1579 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3423 p)

private theorem ec41470_3400_1g1_3438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 26223352322457599989759)) ec41470_3400_1g1_1856) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1856 Bool.false (nat_lit 26223352322457599989759) (ec41470_3400_1g1_3418 p)

private theorem ec41470_3400_1g1_3448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec41470_3400_1g1_60 ec41470_3400_1g1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_914 ec41470_3400_1g1_1361) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3312 p (ec41470_3400_1g1_2455 p)

private theorem ec41470_3400_1g1_3449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_914 ec41470_3400_1g1_1361) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3448 p ec41470_3400_1g1_36

private theorem ec41470_3400_1g1_3459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1554 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1861 ec41470_3400_1g1_1554) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1861 ec41470_3400_1g1_1554 Bool.false Bool.false (ec41470_3400_1g1_3438 p)

private theorem ec41470_3400_1g1_3464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1550) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1550 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3449 p)

private theorem ec41470_3400_1g1_3476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_173 p) ec41470_3400_1g1_67) (Nat.add ec41470_3400_1g1_1181 ec41470_3400_1g1_1189) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2829 p (ec41470_3400_1g1_2779 p)

private theorem ec41470_3400_1g1_3480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_180 p) (ec41470_3400_1g1_138 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1199 ec41470_3400_1g1_1170) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2791 p (ec41470_3400_1g1_2841 p)

private theorem ec41470_3400_1g1_3482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1199 ec41470_3400_1g1_1170) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3480 p (ec41470_3400_1g1_113 p)

private theorem ec41470_3400_1g1_3488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1559) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1559 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3482 p)

private theorem ec41470_3400_1g1_3497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1586 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1567 ec41470_3400_1g1_1586) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1567 ec41470_3400_1g1_1586 Bool.false Bool.false (ec41470_3400_1g1_3488 p)

private theorem ec41470_3400_1g1_3501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_461 p) (ec41470_3400_1g1_463 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1268 ec41470_3400_1g1_1013) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2624 p (ec41470_3400_1g1_3100 p)

private theorem ec41470_3400_1g1_3504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1268 ec41470_3400_1g1_1013) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3501 p (ec41470_3400_1g1_721 p)

private theorem ec41470_3400_1g1_3511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_1047 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1573 ec41470_3400_1g1_1320) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3342 p (ec41470_3400_1g1_2515 p)

private theorem ec41470_3400_1g1_3513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1537) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1537 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3504 p)

private theorem ec41470_3400_1g1_3518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1739 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1548 ec41470_3400_1g1_1739) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1548 ec41470_3400_1g1_1739 Bool.false Bool.false (ec41470_3400_1g1_3513 p)

private theorem ec41470_3400_1g1_3525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1573 ec41470_3400_1g1_1320) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3511 p (ec41470_3400_1g1_2296 p)

private theorem ec41470_3400_1g1_3529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_417 p))) (Nat.add ec41470_3400_1g1_1145 ec41470_3400_1g1_1164) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2894 p (ec41470_3400_1g1_2865 p)

private theorem ec41470_3400_1g1_3533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1851) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1851 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3525 p)

private theorem ec41470_3400_1g1_3537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_576 p) ec41470_3400_1g1_1117 → @Eq Real (ec41470_3400_1g1_576 p) (ec41470_3400_1g1_519 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1536 ec41470_3400_1g1_1117) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p (ec41470_3400_1g1_519 p) (ec41470_3400_1g1_576 p) ec41470_3400_1g1_1536 ec41470_3400_1g1_1117 (ec41470_3400_1g1_3529 p)

private theorem ec41470_3400_1g1_3551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_180 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1169 ec41470_3400_1g1_1101) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2853 p (ec41470_3400_1g1_2955 p)

private theorem ec41470_3400_1g1_3554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1169 ec41470_3400_1g1_1101) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3551 p (ec41470_3400_1g1_840 p)

private theorem ec41470_3400_1g1_3558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec41470_3400_1g1_67 ec41470_3400_1g1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1194 ec41470_3400_1g1_1096) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2797 p (ec41470_3400_1g1_3020 p)

private theorem ec41470_3400_1g1_3560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1194 ec41470_3400_1g1_1096) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3558 p ec41470_3400_1g1_189

private theorem ec41470_3400_1g1_3562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1515) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1515 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3554 p)

private theorem ec41470_3400_1g1_3564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1522) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1522 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3560 p)

private theorem ec41470_3400_1g1_3568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1660 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1531 ec41470_3400_1g1_1660) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1531 ec41470_3400_1g1_1660 Bool.false Bool.false (ec41470_3400_1g1_3564 p)

private theorem ec41470_3400_1g1_3574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_434 p) ec41470_3400_1g1_177) (Nat.add ec41470_3400_1g1_1238 ec41470_3400_1g1_934) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2695 p (ec41470_3400_1g1_3242 p)

private theorem ec41470_3400_1g1_3575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_161 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1206 ec41470_3400_1g1_964) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2756 p (ec41470_3400_1g1_3140 p)

private theorem ec41470_3400_1g1_3578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1206 ec41470_3400_1g1_964) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3575 p (ec41470_3400_1g1_747 p)

private theorem ec41470_3400_1g1_3581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 1333788671999999)) ec41470_3400_1g1_1496) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1496 Bool.false (nat_lit 1333788671999999) (ec41470_3400_1g1_3578 p)

private theorem ec41470_3400_1g1_3584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_576 p))) (Nat.add ec41470_3400_1g1_1105 ec41470_3400_1g1_1113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2973 p (ec41470_3400_1g1_2943 p)

private theorem ec41470_3400_1g1_3586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_432 p) ec41470_3400_1g1_177) (Nat.add ec41470_3400_1g1_1221 ec41470_3400_1g1_934) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2735 p (ec41470_3400_1g1_3242 p)

private theorem ec41470_3400_1g1_3588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_764 p) ec41470_3400_1g1_1042 → @Eq Real (ec41470_3400_1g1_764 p) (ec41470_3400_1g1_726 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1499 ec41470_3400_1g1_1042) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p (ec41470_3400_1g1_726 p) (ec41470_3400_1g1_764 p) ec41470_3400_1g1_1499 ec41470_3400_1g1_1042 (ec41470_3400_1g1_3584 p)

private theorem ec41470_3400_1g1_3592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_504 p) (ec41470_3400_1g1_469 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1141 ec41470_3400_1g1_1061) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2930 p (ec41470_3400_1g1_3032 p)

private theorem ec41470_3400_1g1_3595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1141 ec41470_3400_1g1_1061) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3592 p (ec41470_3400_1g1_468 p)

private theorem ec41470_3400_1g1_3599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1492) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1492 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3595 p)

private theorem ec41470_3400_1g1_3604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1461 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1502 ec41470_3400_1g1_1461) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1502 ec41470_3400_1g1_1461 Bool.false Bool.false (ec41470_3400_1g1_3599 p)

private theorem ec41470_3400_1g1_3606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_607 p) (ec41470_3400_1g1_586 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1130 ec41470_3400_1g1_1057) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2951 p (ec41470_3400_1g1_3050 p)

private theorem ec41470_3400_1g1_3609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1130 ec41470_3400_1g1_1057) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3606 p (ec41470_3400_1g1_581 p)

private theorem ec41470_3400_1g1_3614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1480) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1480 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3609 p)

private theorem ec41470_3400_1g1_3619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec41470_3400_1g1_491 p) (ec41470_3400_1g1_552 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1397 ec41470_3400_1g1_1493) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2392 p (ec41470_3400_1g1_3586 p)

private theorem ec41470_3400_1g1_3620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1397 ec41470_3400_1g1_1493) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3619 p (ec41470_3400_1g1_613 p)

private theorem ec41470_3400_1g1_3622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1858 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1488 ec41470_3400_1g1_1858) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1488 ec41470_3400_1g1_1858 Bool.false Bool.false (ec41470_3400_1g1_3614 p)

private theorem ec41470_3400_1g1_3628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 1333788671999999)) ec41470_3400_1g1_1831) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1831 Bool.true (nat_lit 1333788671999999) (ec41470_3400_1g1_3620 p)

private theorem ec41470_3400_1g1_3640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1548 ec41470_3400_1g1_1739) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3518 p (ec41470_3400_1g1_2612 p)

private theorem ec41470_3400_1g1_3646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_764 p) (ec41470_3400_1g1_607 p))) (Nat.add ec41470_3400_1g1_1045 ec41470_3400_1g1_1052) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3089 p (ec41470_3400_1g1_3053 p)

private theorem ec41470_3400_1g1_3651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec41470_3400_1g1_61 ec41470_3400_1g1_420 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1001 ec41470_3400_1g1_1081) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3151 p (ec41470_3400_1g1_3003 p)

private theorem ec41470_3400_1g1_3652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1001 ec41470_3400_1g1_1081) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3651 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_3400_1g1_3654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_504 p))) (Nat.add ec41470_3400_1g1_1020 ec41470_3400_1g1_1065) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3123 p (ec41470_3400_1g1_3031 p)

private theorem ec41470_3400_1g1_3656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_1025 p) ec41470_3400_1g1_1035 → @Eq Real (ec41470_3400_1g1_1025 p) (ec41470_3400_1g1_977 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1456 ec41470_3400_1g1_1035) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p (ec41470_3400_1g1_977 p) (ec41470_3400_1g1_1025 p) ec41470_3400_1g1_1456 ec41470_3400_1g1_1035 (ec41470_3400_1g1_3646 p)

private theorem ec41470_3400_1g1_3660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec41470_3400_1g1_444 ec41470_3400_1g1_128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1009 ec41470_3400_1g1_1111) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3172 p (ec41470_3400_1g1_2997 p)

private theorem ec41470_3400_1g1_3661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1009 ec41470_3400_1g1_1111) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3660 p ec41470_3400_1g1_297

private theorem ec41470_3400_1g1_3663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 262233523224575999887359)) ec41470_3400_1g1_1453) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1453 Bool.false (nat_lit 262233523224575999887359) (ec41470_3400_1g1_3652 p)

private theorem ec41470_3400_1g1_3667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (ec41470_3400_1g1_743 p) ec41470_3400_1g1_1257 → @Eq Real (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_713 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1450 ec41470_3400_1g1_1257) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2193 p (ec41470_3400_1g1_713 p) (ec41470_3400_1g1_743 p) ec41470_3400_1g1_1450 ec41470_3400_1g1_1257 (ec41470_3400_1g1_3654 p)

private theorem ec41470_3400_1g1_3669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 1024349700095999999599)) ec41470_3400_1g1_1467) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1467 Bool.false (nat_lit 1024349700095999999599) (ec41470_3400_1g1_3661 p)

private theorem ec41470_3400_1g1_3672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2176 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1g1_129 ec41470_3400_1g1_57) (Nat.add ec41470_3400_1g1_1087 ec41470_3400_1g1_955) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3047 p (ec41470_3400_1g1_3161 p)

private theorem ec41470_3400_1g1_3675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1526 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1469 ec41470_3400_1g1_1526) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1469 ec41470_3400_1g1_1526 Bool.false Bool.false (ec41470_3400_1g1_3669 p)

private theorem ec41470_3400_1g1_3698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec41470_3400_1g1_114 ec41470_3400_1g1_443 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_968 ec41470_3400_1g1_1010) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3216 p (ec41470_3400_1g1_3147 p)

private theorem ec41470_3400_1g1_3699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_968 ec41470_3400_1g1_1010) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3698 p ec41470_3400_1g1_296

private theorem ec41470_3400_1g1_3702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_466 p) (ec41470_3400_1g1_210 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_991 ec41470_3400_1g1_937) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3189 p (ec41470_3400_1g1_3184 p)

private theorem ec41470_3400_1g1_3704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_991 ec41470_3400_1g1_937) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3702 p (ec41470_3400_1g1_364 p)

private theorem ec41470_3400_1g1_3707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 9)) ec41470_3400_1g1_1434) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1434 Bool.false (nat_lit 9) (ec41470_3400_1g1_3699 p)

private theorem ec41470_3400_1g1_3710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3400_1g1_174 ec41470_3400_1g1_441 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_940 ec41470_3400_1g1_1012) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3290 p (ec41470_3400_1g1_3145 p)

private theorem ec41470_3400_1g1_3712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_940 ec41470_3400_1g1_1012) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3710 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_3400_1g1_3713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 133378867199)) ec41470_3400_1g1_1424) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1424 Bool.false (nat_lit 133378867199) (ec41470_3400_1g1_3704 p)

private theorem ec41470_3400_1g1_3716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1910 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1437 ec41470_3400_1g1_1910) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1437 ec41470_3400_1g1_1910 Bool.false Bool.false (ec41470_3400_1g1_3707 p)

private theorem ec41470_3400_1g1_3720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1598 ec41470_3400_1g1_1644) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3366 p (ec41470_3400_1g1_3081 p)

private theorem ec41470_3400_1g1_3722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 8706972450815999996456)) ec41470_3400_1g1_1427) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1427 Bool.true (nat_lit 8706972450815999996456) (ec41470_3400_1g1_3712 p)

private theorem ec41470_3400_1g1_3723 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1703 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1428 ec41470_3400_1g1_1703) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1428 ec41470_3400_1g1_1703 Bool.false Bool.false (ec41470_3400_1g1_3713 p)

private theorem ec41470_3400_1g1_3725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_304 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1127 ec41470_3400_1g1_1561) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2934 p (ec41470_3400_1g1_3476 p)

private theorem ec41470_3400_1g1_3728 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1127 ec41470_3400_1g1_1561) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3725 p (ec41470_3400_1g1_1753 p)

private theorem ec41470_3400_1g1_3734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1923 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1433 ec41470_3400_1g1_1923) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1433 ec41470_3400_1g1_1923 Bool.true Bool.false (ec41470_3400_1g1_3722 p)

private theorem ec41470_3400_1g1_3737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1799) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1799 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3728 p)

private theorem ec41470_3400_1g1_3766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_576 p) (ec41470_3400_1g1_519 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1536 ec41470_3400_1g1_1117) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3537 p (ec41470_3400_1g1_2942 p)

private theorem ec41470_3400_1g1_3770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1536 ec41470_3400_1g1_1117) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3766 p (ec41470_3400_1g1_2265 p)

private theorem ec41470_3400_1g1_3774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1613 ec41470_3400_1g1_1592) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3324 p (ec41470_3400_1g1_3389 p)

private theorem ec41470_3400_1g1_3775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1790) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1790 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3770 p)

private theorem ec41470_3400_1g1_3780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_713 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1450 ec41470_3400_1g1_1257) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3667 p (ec41470_3400_1g1_2642 p)

private theorem ec41470_3400_1g1_3782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1999 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1916 ec41470_3400_1g1_1999) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1916 ec41470_3400_1g1_1999 Bool.false Bool.false (ec41470_3400_1g1_3774 p)

private theorem ec41470_3400_1g1_3787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1450 ec41470_3400_1g1_1257) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3780 p (ec41470_3400_1g1_2111 p)

private theorem ec41470_3400_1g1_3795 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1766) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1766 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3787 p)

private theorem ec41470_3400_1g1_3804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1802 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1768 ec41470_3400_1g1_1802) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1768 ec41470_3400_1g1_1802 Bool.false Bool.false (ec41470_3400_1g1_3795 p)

private theorem ec41470_3400_1g1_3811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1681 ec41470_3400_1g1_1509) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2926 p (ec41470_3400_1g1_3581 p)

private theorem ec41470_3400_1g1_3814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1531 ec41470_3400_1g1_1660) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3568 p (ec41470_3400_1g1_2993 p)

private theorem ec41470_3400_1g1_3820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_2020 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1913 ec41470_3400_1g1_2020) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1913 ec41470_3400_1g1_2020 Bool.false Bool.false (ec41470_3400_1g1_3814 p)

private theorem ec41470_3400_1g1_3841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1861 ec41470_3400_1g1_1554) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3459 p (ec41470_3400_1g1_3464 p)

private theorem ec41470_3400_1g1_3845 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_764 p) (ec41470_3400_1g1_726 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1499 ec41470_3400_1g1_1042) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3588 p (ec41470_3400_1g1_3070 p)

private theorem ec41470_3400_1g1_3851 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1499 ec41470_3400_1g1_1042) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3845 p (ec41470_3400_1g1_2287 p)

private theorem ec41470_3400_1g1_3854 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1567 ec41470_3400_1g1_1586) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3497 p (ec41470_3400_1g1_3435 p)

private theorem ec41470_3400_1g1_3858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1746) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1746 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3851 p)

private theorem ec41470_3400_1g1_3864 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1971 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1749 ec41470_3400_1g1_1971) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1749 ec41470_3400_1g1_1971 Bool.false Bool.false (ec41470_3400_1g1_3858 p)

private theorem ec41470_3400_1g1_3865 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec41470_3400_1g1_482 p) (ec41470_3400_1g1_555 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_951 ec41470_3400_1g1_1506) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3245 p (ec41470_3400_1g1_3574 p)

private theorem ec41470_3400_1g1_3867 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_951 ec41470_3400_1g1_1506) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3865 p (ec41470_3400_1g1_614 p)

private theorem ec41470_3400_1g1_3870 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2035199)) ec41470_3400_1g1_1726) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1726 Bool.true (nat_lit 2035199) (ec41470_3400_1g1_3867 p)

private theorem ec41470_3400_1g1_3873 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1968 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1733 ec41470_3400_1g1_1968) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1733 ec41470_3400_1g1_1968 Bool.true Bool.false (ec41470_3400_1g1_3870 p)

private theorem ec41470_3400_1g1_3877 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1428 ec41470_3400_1g1_1703) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3723 p (ec41470_3400_1g1_2812 p)

private theorem ec41470_3400_1g1_3879 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1951 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1903 ec41470_3400_1g1_1951) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1903 ec41470_3400_1g1_1951 Bool.false Bool.false (ec41470_3400_1g1_3877 p)

private theorem ec41470_3400_1g1_3881 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_1025 p) (ec41470_3400_1g1_977 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1456 ec41470_3400_1g1_1035) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3656 p (ec41470_3400_1g1_3087 p)

private theorem ec41470_3400_1g1_3886 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1456 ec41470_3400_1g1_1035) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3881 p (ec41470_3400_1g1_2295 p)

private theorem ec41470_3400_1g1_3888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1629 ec41470_3400_1g1_1835) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3269 p (ec41470_3400_1g1_3628 p)

private theorem ec41470_3400_1g1_3889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1696) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1696 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3886 p)

private theorem ec41470_3400_1g1_3893 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_2026 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1952 ec41470_3400_1g1_2026) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1952 ec41470_3400_1g1_2026 Bool.true Bool.true (ec41470_3400_1g1_3888 p)

private theorem ec41470_3400_1g1_3897 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1855 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1706 ec41470_3400_1g1_1855) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1706 ec41470_3400_1g1_1855 Bool.false Bool.false (ec41470_3400_1g1_3889 p)

private theorem ec41470_3400_1g1_3900 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1622 ec41470_3400_1g1_1930) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3315 p (ec41470_3400_1g1_3640 p)

private theorem ec41470_3400_1g1_3906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec41470_3400_1g1_56 ec41470_3400_1g1_286 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_916 ec41470_3400_1g1_1446) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3287 p (ec41470_3400_1g1_3672 p)

private theorem ec41470_3400_1g1_3908 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_916 ec41470_3400_1g1_1446) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3906 p ec41470_3400_1g1_292

private theorem ec41470_3400_1g1_3910 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1650) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2204 p ec41470_3400_1g1_1650 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3908 p)

private theorem ec41470_3400_1g1_3913 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1893 ec41470_3400_1g1_1795) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2872 p (ec41470_3400_1g1_3775 p)

private theorem ec41470_3400_1g1_3931 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1686 ec41470_3400_1g1_1955) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2873 p (ec41470_3400_1g1_3841 p)

private theorem ec41470_3400_1g1_3941 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1469 ec41470_3400_1g1_1526) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3675 p (ec41470_3400_1g1_3562 p)

private theorem ec41470_3400_1g1_3944 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1987 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1876 ec41470_3400_1g1_1987) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1876 ec41470_3400_1g1_1987 Bool.false Bool.false (ec41470_3400_1g1_3941 p)

private theorem ec41470_3400_1g1_3949 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1502 ec41470_3400_1g1_1461) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3604 p (ec41470_3400_1g1_3663 p)

private theorem ec41470_3400_1g1_3954 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1621 ec41470_3400_1g1_1909) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3319 p (ec41470_3400_1g1_3854 p)

private theorem ec41470_3400_1g1_3964 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1633 ec41470_3400_1g1_1658) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3157 p (ec41470_3400_1g1_3910 p)

private theorem ec41470_3400_1g1_3967 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_1969 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1929 ec41470_3400_1g1_1969) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_1929 ec41470_3400_1g1_1969 Bool.false Bool.false (ec41470_3400_1g1_3964 p)

private theorem ec41470_3400_1g1_3970 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1873 ec41470_3400_1g1_1993) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3356 p (ec41470_3400_1g1_3913 p)

private theorem ec41470_3400_1g1_3972 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_2031 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_2062 ec41470_3400_1g1_2031) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_2062 ec41470_3400_1g1_2031 Bool.false Bool.false (ec41470_3400_1g1_3970 p)

private theorem ec41470_3400_1g1_3973 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1433 ec41470_3400_1g1_1923) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3734 p (ec41470_3400_1g1_3720 p)

private theorem ec41470_3400_1g1_3976 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1706 ec41470_3400_1g1_1855) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3897 p (ec41470_3400_1g1_3533 p)

private theorem ec41470_3400_1g1_3979 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1437 ec41470_3400_1g1_1910) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3716 p (ec41470_3400_1g1_3811 p)

private theorem ec41470_3400_1g1_3982 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1768 ec41470_3400_1g1_1802) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3804 p (ec41470_3400_1g1_3737 p)

private theorem ec41470_3400_1g1_3988 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1916 ec41470_3400_1g1_1999) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3782 p (ec41470_3400_1g1_3900 p)

private theorem ec41470_3400_1g1_3990 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1488 ec41470_3400_1g1_1858) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3622 p (ec41470_3400_1g1_3949 p)

private theorem ec41470_3400_1g1_3999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1913 ec41470_3400_1g1_2020) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3820 p (ec41470_3400_1g1_3931 p)

private theorem ec41470_3400_1g1_4002 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_2065 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_2084 ec41470_3400_1g1_2065) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_2084 ec41470_3400_1g1_2065 Bool.false Bool.false (ec41470_3400_1g1_3999 p)

private theorem ec41470_3400_1g1_4011 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1749 ec41470_3400_1g1_1971) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3864 p (ec41470_3400_1g1_3976 p)

private theorem ec41470_3400_1g1_4014 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1876 ec41470_3400_1g1_1987) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3944 p (ec41470_3400_1g1_3954 p)

private theorem ec41470_3400_1g1_4016 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1733 ec41470_3400_1g1_1968) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3873 p (ec41470_3400_1g1_3982 p)

private theorem ec41470_3400_1g1_4021 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1903 ec41470_3400_1g1_1951) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3879 p (ec41470_3400_1g1_3990 p)

private theorem ec41470_3400_1g1_4023 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_2055 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_2042 ec41470_3400_1g1_2055) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_2042 ec41470_3400_1g1_2055 Bool.false Bool.false (ec41470_3400_1g1_4021 p)

private theorem ec41470_3400_1g1_4027 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1929 ec41470_3400_1g1_1969) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3967 p (ec41470_3400_1g1_3979 p)

private theorem ec41470_3400_1g1_4041 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_1952 ec41470_3400_1g1_2026) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3893 p (ec41470_3400_1g1_4016 p)

private theorem ec41470_3400_1g1_4044 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_2141 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_2106 ec41470_3400_1g1_2141) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2186 p ec41470_3400_1g1_2106 ec41470_3400_1g1_2141 Bool.true Bool.false (ec41470_3400_1g1_4041 p)

private theorem ec41470_3400_1g1_4050 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_2062 ec41470_3400_1g1_2031) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3972 p (ec41470_3400_1g1_4011 p)

private theorem ec41470_3400_1g1_4058 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_2084 ec41470_3400_1g1_2065) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_4002 p (ec41470_3400_1g1_4027 p)

private theorem ec41470_3400_1g1_4059 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) ec41470_3400_1g1_2267 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_2169 ec41470_3400_1g1_2267) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2305 p (ec41470_3400_1g1_4058 p)

private theorem ec41470_3400_1g1_4062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_2042 ec41470_3400_1g1_2055) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_4023 p (ec41470_3400_1g1_4014 p)

private theorem ec41470_3400_1g1_4068 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_2106 ec41470_3400_1g1_2141) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_4044 p (ec41470_3400_1g1_4050 p)

private theorem ec41470_3400_1g1_4076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2176 p) (Nat.add ec41470_3400_1g1_2169 ec41470_3400_1g1_2267) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_4059 p (ec41470_3400_1g1_4068 p)

private theorem ec41470_3400_1g1_4077 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (ec41470_3400_1g1_22 (ec41470_3400_1g1_541 p) (ec41470_3400_1g1_1168 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (ec41470_3400_1g1_22 (ec41470_3400_1g1_541 p) (ec41470_3400_1g1_1168 p))) ↦ ec41470_3400_1g1_2382 p (ec41470_3400_1g1_2385 p (ec41470_3400_1g1_2186 p ec41470_3400_1g1_2153 ec41470_3400_1g1_2145 Bool.true Bool.false (ec41470_3400_1g1_2186 p ec41470_3400_1g1_2044 ec41470_3400_1g1_2074 Bool.true Bool.false (ec41470_3400_1g1_2186 p ec41470_3400_1g1_1847 ec41470_3400_1g1_1979 Bool.true Bool.true (ec41470_3400_1g1_2186 p ec41470_3400_1g1_1720 ec41470_3400_1g1_961 Bool.true Bool.true (ec41470_3400_1g1_2204 p ec41470_3400_1g1_1714 Bool.true (nat_lit 2559) (ec41470_3400_1g1_2653 p (ec41470_3400_1g1_1185 p (ec41470_3400_1g1_541 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec41470_3400_1g1_541 p) (ec41470_3400_1g1_1168 p) h) (ec41470_3400_1g1_2368 p)))) (ec41470_3400_1g1_3309 p)) (ec41470_3400_1g1_3973 p)) (ec41470_3400_1g1_3988 p)) (ec41470_3400_1g1_4062 p)) (ec41470_3400_1g1_4076 p)) ((by decide +kernel))

private theorem ec41470_3400_1g1_4080 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), ec41470_3400_1g1_22 (ec41470_3400_1g1_541 p) (ec41470_3400_1g1_1168 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @Classical.byContradiction (ec41470_3400_1g1_22 (ec41470_3400_1g1_541 p) (ec41470_3400_1g1_1168 p)) (ec41470_3400_1g1_4077 p)

private theorem ec41470_3400_1g1_4093_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (ec41470_3400_1g1_22 (ec41470_3400_1g1_486 p r) (ec41470_3400_1g1_1168 p)) (ec41470_3400_1g1_22 (ec41470_3400_1g1_541 p) (ec41470_3400_1g1_1168 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_4092_q842 p r (ec41470_3400_1g1_4080 p)

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4093_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4093_q842_oai
