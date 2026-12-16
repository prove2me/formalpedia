-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7169_1_905_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:58:58.388481+00:00
-- url     : https://prove2.me/submissions/3b546357-231e-48ee-b560-189684505fd6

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
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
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
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_e5.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_neg_rule_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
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

private theorem ec41470_3772_1_696 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_3772_1_564 ec41470_3772_1_113) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_3772_1_113) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_3772_1_113) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_3772_1_564 ec41470_3772_1_113 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_3772_1_715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3772_1_552 (ec41470_3772_1_117 p)) (ec41470_3772_1_117 p) Bool.false (nat_lit 64) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3772_1_552 (ec41470_3772_1_117 p) Bool.false (nat_lit 64) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 64))

private theorem ec41470_3772_1_1081 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989

private theorem ec41470_3772_1_1082 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989

private theorem ec41470_3772_1_1085 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989 ec41470_3772_1_123 ec41470_3772_1_989 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989

private theorem ec41470_3772_1_1630 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989 ec41470_3772_1_0 ec41470_3772_1_342 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989 ec41470_3772_1_0 ec41470_3772_1_797 ec41470_3772_1_342 ec41470_3772_1_1085

private theorem ec41470_3772_1_1962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7441876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7441876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7441876) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)

private theorem ec41470_3772_1_1963 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7441876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7441876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7441876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_811 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)

private theorem ec41470_3772_1_1964 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)

private theorem ec41470_3772_1_1966 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7441876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7441876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7441876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_811 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)

private theorem ec41470_3772_1_1968 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_3772_1_1965 p r)

private theorem ec41470_3772_1_1969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3772_1_1965 p r)

private theorem ec41470_3772_1_1975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3772_1_1965 p r)

private theorem ec41470_3772_1_2098 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_797 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989 (Nat.add ec41470_3772_1_413 ec41470_3772_1_567) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_797 (nat_lit 0) (ec41470_3772_1_144 ec41470_3772_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_3772_1_1094) (ec41470_3772_1_1081 ec41470_3772_1_0 ec41470_3772_1_797 ec41470_3772_1_342 ec41470_3772_1_1085) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3772_1_1094 ec41470_3772_1_413 ec41470_3772_1_567 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3772_1_1094 ec41470_3772_1_250 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3772_1_1094 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_128 (nat_lit 0) ec41470_3772_1_154 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_3772_1_1094) (ec41470_3772_1_1082 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_3772_1_1630) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3772_1_1094 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_3772_1_128) ec41470_3772_1_797 ec41470_3772_1_255 ec41470_3772_1_244 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3772_1_1094 ec41470_3772_1_128 ec41470_3772_1_166 (nat_lit 10000000000) (ec41470_3772_1_1081 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_3772_1_1630)) (ec41470_3772_1_1082 ec41470_3772_1_0 ec41470_3772_1_797 ec41470_3772_1_342 ec41470_3772_1_1085) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_3772_1_797 ec41470_3772_1_128 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_3772_1_696)))

private theorem ec41470_3772_1_2103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_117 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_797 (ec41470_3772_1_117 p) ec41470_3772_1_2098 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_3772_1_2118 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_781 (ec41470_3772_1_1943 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_781 (ec41470_3772_1_753 p) (ec41470_3772_1_1943 p r) (ec41470_3772_1_1964 p r)

private theorem ec41470_3772_1_2150 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_755 (ec41470_3772_1_1931 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_755 ec41470_3772_1_62 (ec41470_3772_1_1931 p r) (ec41470_3772_1_2118 p r)

private theorem ec41470_3772_1_2161 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_738 (ec41470_3772_1_1927 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_738 (ec41470_3772_1_118 p) (ec41470_3772_1_1927 p r) (ec41470_3772_1_2150 p r)

private theorem ec41470_3772_1_2167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_695 (ec41470_3772_1_1920 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_695 ec41470_3772_1_71 (ec41470_3772_1_1920 p r) (ec41470_3772_1_2161 p r)

private theorem ec41470_3772_1_2176 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_679 (ec41470_3772_1_1898 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_679 (ec41470_3772_1_794 p) (ec41470_3772_1_1898 p r) (ec41470_3772_1_2167 p r)

private theorem ec41470_3772_1_2180 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_633 (ec41470_3772_1_1876 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_633 (ec41470_3772_1_92 p r) (ec41470_3772_1_1876 p r) (ec41470_3772_1_2176 p r)

private theorem ec41470_3772_1_2184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_607 (ec41470_3772_1_1858 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_607 (ec41470_3772_1_598 p) (ec41470_3772_1_1858 p r) (ec41470_3772_1_2180 p r)

private theorem ec41470_3772_1_2218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_586 (ec41470_3772_1_1838 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_586 (ec41470_3772_1_597 p) (ec41470_3772_1_1838 p r) (ec41470_3772_1_2184 p r)

private theorem ec41470_3772_1_2238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (ec41470_3772_1_180 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_811 ec41470_3772_1_575) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1966 p r ec41470_3772_1_575 (ec41470_3772_1_180 p) (ec41470_3772_1_1819 p r) (ec41470_3772_1_2218 p r)

private theorem ec41470_3772_1_2240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_575 (ec41470_3772_1_1819 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_575 (ec41470_3772_1_180 p) (ec41470_3772_1_1819 p r) (ec41470_3772_1_2218 p r)

private theorem ec41470_3772_1_2257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) ec41470_3772_1_66 ec41470_3772_1_874 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_180 p) ec41470_3772_1_66) (Nat.add ec41470_3772_1_1049 ec41470_3772_1_874) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1975 p r (ec41470_3772_1_180 p) ec41470_3772_1_66 ec41470_3772_1_1049 ec41470_3772_1_874 (ec41470_3772_1_2238 p r)

private theorem ec41470_3772_1_2261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_545 (ec41470_3772_1_1795 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_545 (ec41470_3772_1_630 p) (ec41470_3772_1_1795 p r) (ec41470_3772_1_2240 p r)

private theorem ec41470_3772_1_2274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_497 (ec41470_3772_1_1715 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_497 (ec41470_3772_1_934 p r) (ec41470_3772_1_1715 p) (ec41470_3772_1_2261 p r)

private theorem ec41470_3772_1_2294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_473 ec41470_3772_1_1499 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_473 (ec41470_3772_1_1113 p) ec41470_3772_1_1499 (ec41470_3772_1_2274 p r)

private theorem ec41470_3772_1_2313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_396 ec41470_3772_1_1430 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_396 ec41470_3772_1_69 ec41470_3772_1_1430 (ec41470_3772_1_2294 p r)

private theorem ec41470_3772_1_2332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) ec41470_3772_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_811 ec41470_3772_1_285) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1966 p r ec41470_3772_1_285 ec41470_3772_1_73 ec41470_3772_1_1358 (ec41470_3772_1_2313 p r)

private theorem ec41470_3772_1_2333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_285 ec41470_3772_1_1358 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_285 ec41470_3772_1_73 ec41470_3772_1_1358 (ec41470_3772_1_2313 p r)

private theorem ec41470_3772_1_2353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec41470_3772_1_73) (Nat.mul (nat_lit 6) ec41470_3772_1_946) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1969 p r ec41470_3772_1_73 ec41470_3772_1_946 (nat_lit 6) (ec41470_3772_1_2332 p r)

private theorem ec41470_3772_1_2357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_156 ec41470_3772_1_953 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_156 ec41470_3772_1_817 ec41470_3772_1_953 (ec41470_3772_1_2333 p r)

private theorem ec41470_3772_1_2374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_124 ec41470_3772_1_581 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_124 ec41470_3772_1_587 ec41470_3772_1_581 (ec41470_3772_1_2357 p r)

private theorem ec41470_3772_1_2395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_811 ec41470_3772_1_50) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1963 p r ec41470_3772_1_50 ec41470_3772_1_66 ec41470_3772_1_401 (ec41470_3772_1_2374 p r)

private theorem ec41470_3772_1_2396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) ec41470_3772_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_811 ec41470_3772_1_50) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1966 p r ec41470_3772_1_50 ec41470_3772_1_66 ec41470_3772_1_401 (ec41470_3772_1_2374 p r)

private theorem ec41470_3772_1_2431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec41470_3772_1_73) ec41470_3772_1_959 → @Eq Real ec41470_3772_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec41470_3772_1_73) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_877 ec41470_3772_1_959) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1968 p r ec41470_3772_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec41470_3772_1_73) ec41470_3772_1_877 ec41470_3772_1_959 (ec41470_3772_1_2395 p r)

private theorem ec41470_3772_1_2640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_180 p) ec41470_3772_1_66) (Nat.add ec41470_3772_1_1049 ec41470_3772_1_874) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2257 p r (ec41470_3772_1_2396 p r)

private theorem ec41470_3772_1_2665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_753 p) (ec41470_3772_1_203 p ec41470_3772_1_66) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1207 ec41470_3772_1_1386) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1968 p r (ec41470_3772_1_753 p) (ec41470_3772_1_203 p ec41470_3772_1_66) ec41470_3772_1_1207 ec41470_3772_1_1386 (ec41470_3772_1_1963 p r ec41470_3772_1_781 (ec41470_3772_1_753 p) (ec41470_3772_1_1943 p r) (ec41470_3772_1_1964 p r)) (ec41470_3772_1_2640 p r)

private theorem ec41470_3772_1_2675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1207 ec41470_3772_1_1386) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2665 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3772_1_722 p) (ec41470_3772_1_117 p) Bool.false (nat_lit 64) (nat_lit 1) (ec41470_3772_1_715 p) ((by decide +kernel))).1 (ec41470_3772_1_2103 p))

private theorem ec41470_3772_1_2678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3772_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec41470_3772_1_73) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_877 ec41470_3772_1_959) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2431 p r (ec41470_3772_1_2353 p r)

private theorem ec41470_3772_1_2679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_877 ec41470_3772_1_959) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2678 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 64) (nat_lit 6) (nat_lit 2) ((by decide +kernel)))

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

private theorem ec41470_7169_1_12 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 512) (@instOfNatAtLeastTwo Real (nat_lit 512) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 511) (instOfNatNat (nat_lit 511))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 196) (instOfNatNat (nat_lit 196))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (@OAI.NumberTheory.ABC.Effective.Fold.Plan.bounds p r).1

private theorem ec41470_7169_1_29 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_2 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7169_1_2 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_2 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7169_1_2 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7169_1_2 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_2 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_2 p) → @LE.le Real Real.instLE (ec41470_7169_1_2 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7169_1_2 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_7169_1_2 p)

private theorem ec41470_7169_1_42 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2.2.2.2.2.2.1

private theorem ec41470_7169_1_58 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 64) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 64) (nat_lit 6) (nat_lit 2) ((by decide +kernel))

private theorem ec41470_7169_1_59 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 512) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 512) (nat_lit 9) (nat_lit 2) ((by decide +kernel))

private theorem ec41470_7169_1_88 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_2 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7169_1_2 p) ec41470_7169_1_25)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7169_1_2 p) ec41470_7169_1_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7169_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_2 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_2 p) → @LE.le Real Real.instLE (ec41470_7169_1_2 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7169_1_2 p) ec41470_7169_1_25) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7169_1_29 p ec41470_7169_1_25 ((by decide +kernel))).2

private theorem ec41470_7169_1_89 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_2 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7169_1_2 p) ec41470_7169_1_22)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7169_1_2 p) ec41470_7169_1_22)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7169_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_2 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_2 p) → @LE.le Real Real.instLE (ec41470_7169_1_2 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7169_1_2 p) ec41470_7169_1_22) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7169_1_29 p ec41470_7169_1_22 ((by decide +kernel))).2

private theorem ec41470_7169_1_94 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_30 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7169_1_30 p) ec41470_7169_1_28)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7169_1_30 p) ec41470_7169_1_28)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7169_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_30 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_30 p) → @LE.le Real Real.instLE (ec41470_7169_1_30 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7169_1_30 p) ec41470_7169_1_28) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_7169_1_30 p) ec41470_7169_1_28 ((by decide +kernel))).2

private theorem ec41470_7169_1_95 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7169_1_30 p) ec41470_7169_1_28)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7169_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_30 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7169_1_94 p).2.1

private theorem ec41470_7169_1_111 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_7169_1_108 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_108 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_7169_1_108 p)

private theorem ec41470_7169_1_116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_7169_1_107 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_107 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_107 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7169_1_107 p))) (And (@LT.lt Real Real.instLT (ec41470_7169_1_107 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_7169_1_107 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_107 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7169_1_107 p))) (@LE.le Real Real.instLE (ec41470_7169_1_107 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_7169_1_107 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_7169_1_107 p)

private theorem ec41470_7169_1_133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_7169_1_98 ec41470_7169_1_24) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_7169_1_24) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_7169_1_24) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_7169_1_98 ec41470_7169_1_24 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_7169_1_135 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_7169_1_99 (ec41470_7169_1_30 p)) (ec41470_7169_1_30 p) Bool.false (nat_lit 64) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_7169_1_99 (ec41470_7169_1_30 p) Bool.false (nat_lit 64) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 64))

private theorem ec41470_7169_1_143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_7169_1_137 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_137 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_137 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7169_1_137 p))) (And (@LT.lt Real Real.instLT (ec41470_7169_1_137 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_7169_1_137 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_137 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7169_1_137 p))) (@LE.le Real Real.instLE (ec41470_7169_1_137 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_7169_1_137 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_7169_1_137 p)

private theorem ec41470_7169_1_146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_7169_1_137 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_137 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7169_1_143 p).1

private theorem ec41470_7169_1_147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_137 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7169_1_137 p))) (And (@LT.lt Real Real.instLT (ec41470_7169_1_137 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_7169_1_137 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_137 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7169_1_137 p))) (@LE.le Real Real.instLE (ec41470_7169_1_137 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_7169_1_137 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7169_1_143 p).2

private theorem ec41470_7169_1_159 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_7169_1_157 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_157 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_7169_1_157 p)

private theorem ec41470_7169_1_168 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_9 p r) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_150 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_9 p r) → @LT.lt Real Real.instLT (ec41470_7169_1_150 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7169_1_9 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_150 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7169_1_9 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_7169_1_150 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_9 p r) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_150 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_9 p r) → @LE.le Real Real.instLE (ec41470_7169_1_150 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7169_1_9 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_150 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7169_1_9 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_7169_1_150 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_9 p r) → @LE.le Real Real.instLE (ec41470_7169_1_9 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_150 p) → @LE.le Real Real.instLE (ec41470_7169_1_150 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_9 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_150 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_9 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_150 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p)

private theorem ec41470_7169_1_172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_9 p r) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_150 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_9 p r) → @LE.le Real Real.instLE (ec41470_7169_1_150 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7169_1_9 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_150 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7169_1_9 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_7169_1_150 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_9 p r) → @LE.le Real Real.instLE (ec41470_7169_1_9 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_150 p) → @LE.le Real Real.instLE (ec41470_7169_1_150 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_9 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_150 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_9 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_150 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_7169_1_168 p r).2.2.2.2

private theorem ec41470_7169_1_184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_108 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_120 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_108 p) (ec41470_7169_1_120 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_108 p) → @LT.lt Real Real.instLT (ec41470_7169_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_108 p) (ec41470_7169_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7169_1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_120 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_108 p) (ec41470_7169_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7169_1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_7169_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_108 p) (ec41470_7169_1_120 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_108 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_120 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_108 p) (ec41470_7169_1_120 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_108 p) → @LE.le Real Real.instLE (ec41470_7169_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_108 p) (ec41470_7169_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7169_1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_120 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_108 p) (ec41470_7169_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7169_1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_7169_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_108 p) (ec41470_7169_1_120 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_108 p) → @LE.le Real Real.instLE (ec41470_7169_1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_108 p) (ec41470_7169_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7169_1_120 p) → @LE.le Real Real.instLE (ec41470_7169_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_108 p) (ec41470_7169_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_108 p) (ec41470_7169_1_120 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_108 p) (ec41470_7169_1_120 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_108 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_120 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_108 p) (ec41470_7169_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_108 p) (ec41470_7169_1_120 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_108 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_120 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_7169_1_108 p) (ec41470_7169_1_120 p)

private theorem ec41470_7169_1_190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_7169_1_102 (ec41470_7169_1_117 p)) (ec41470_7169_1_117 p) Bool.false (nat_lit 512) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_7169_1_102 (ec41470_7169_1_117 p) Bool.false (nat_lit 512) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 512))

private theorem ec41470_7169_1_212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec41470_7169_1_27 (ec41470_7169_1_187 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec41470_7169_1_27 (ec41470_7169_1_187 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_27 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 260) ec41470_7169_1_27 (ec41470_7169_1_187 p)

private theorem ec41470_7169_1_214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec41470_7169_1_27 (ec41470_7169_1_187 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec41470_7169_1_27 (ec41470_7169_1_187 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_27 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 260) ec41470_7169_1_27 (ec41470_7169_1_187 p)

private theorem ec41470_7169_1_219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec41470_7169_1_27 (ec41470_7169_1_187 p) ec41470_7169_1_27 (ec41470_7169_1_187 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 260) ec41470_7169_1_27 (ec41470_7169_1_187 p)

private theorem ec41470_7169_1_220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_213 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_7169_1_213 p)

private theorem ec41470_7169_1_221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_213 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_7169_1_213 p)

private theorem ec41470_7169_1_231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_7169_1_193 p) (ec41470_7169_1_9 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_7169_1_9 p r) (ec41470_7169_1_193 p) (ec41470_7169_1_12 p r)

private theorem ec41470_7169_1_232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_9 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_193 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_7169_1_9 p r) (ec41470_7169_1_193 p) (ec41470_7169_1_12 p r)

private theorem ec41470_7169_1_239 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_7169_1_31 ec41470_7169_1_210 ec41470_7169_1_31 ec41470_7169_1_210 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_7169_1_31 ec41470_7169_1_210

private theorem ec41470_7169_1_240 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_7169_1_31 ec41470_7169_1_210 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_7169_1_31 ec41470_7169_1_210) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_31 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_7169_1_31 ec41470_7169_1_210

private theorem ec41470_7169_1_244 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_7169_1_31 ec41470_7169_1_210 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_7169_1_31 ec41470_7169_1_210) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_31 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_7169_1_31 ec41470_7169_1_210

private theorem ec41470_7169_1_257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_213 p) ec41470_7169_1_77 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_213 p) (Nat.mul (Nat.succ n) ec41470_7169_1_77) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_7169_1_213 p) ec41470_7169_1_77

private theorem ec41470_7169_1_297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2052) ec41470_7169_1_33 (ec41470_7169_1_287 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2052) ec41470_7169_1_33 (ec41470_7169_1_287 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_33 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 2052) ec41470_7169_1_33 (ec41470_7169_1_287 p)

private theorem ec41470_7169_1_298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_213 p) ec41470_7169_1_90 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_213 p) ec41470_7169_1_104 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_213 p) (Nat.add ec41470_7169_1_90 ec41470_7169_1_104) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_7169_1_213 p) ec41470_7169_1_90 ec41470_7169_1_104

private theorem ec41470_7169_1_303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2052) ec41470_7169_1_33 (ec41470_7169_1_287 p) ec41470_7169_1_33 (ec41470_7169_1_287 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 2052) ec41470_7169_1_33 (ec41470_7169_1_287 p)

private theorem ec41470_7169_1_304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2052) ec41470_7169_1_33 (ec41470_7169_1_287 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2052) ec41470_7169_1_33 (ec41470_7169_1_287 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_33 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 2052) ec41470_7169_1_33 (ec41470_7169_1_287 p)

private theorem ec41470_7169_1_306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_302 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_7169_1_302 p)

private theorem ec41470_7169_1_307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_302 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_7169_1_302 p)

private theorem ec41470_7169_1_309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_7169_1_300 p r))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_7169_1_300 p r))) (ec41470_7169_1_300 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_7169_1_300 p r)

private theorem ec41470_7169_1_326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_302 p) ec41470_7169_1_65 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_302 p) (Nat.mul (Nat.succ n) ec41470_7169_1_65) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_7169_1_302 p) ec41470_7169_1_65

private theorem ec41470_7169_1_334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_7169_1_331 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_7169_1_331 p))) (ec41470_7169_1_331 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_7169_1_331 p)

private theorem ec41470_7169_1_350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_302 p) ec41470_7169_1_84 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_302 p) ec41470_7169_1_101 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_302 p) (Nat.add ec41470_7169_1_84 ec41470_7169_1_101) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_7169_1_302 p) ec41470_7169_1_84 ec41470_7169_1_101

private theorem ec41470_7169_1_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec41470_7169_1_27 (ec41470_7169_1_187 p)) (ec41470_7169_1_30 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_27 ec41470_7169_1_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7169_1_214 p ec41470_7169_1_1 (ec41470_7169_1_30 p) (ec41470_7169_1_158 p) (ec41470_7169_1_219 p)

private theorem ec41470_7169_1_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec41470_7169_1_27 (ec41470_7169_1_187 p) ec41470_7169_1_1 (ec41470_7169_1_158 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 260) ec41470_7169_1_27 (ec41470_7169_1_187 p) ec41470_7169_1_1 (ec41470_7169_1_30 p) (ec41470_7169_1_158 p) (ec41470_7169_1_219 p)

private theorem ec41470_7169_1_402 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_7169_1_31 ec41470_7169_1_210 ec41470_7169_1_4 ec41470_7169_1_75 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_7169_1_31 ec41470_7169_1_210 ec41470_7169_1_4 ec41470_7169_1_154 ec41470_7169_1_75 ec41470_7169_1_239

private theorem ec41470_7169_1_430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec41470_7169_1_27 (ec41470_7169_1_187 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_137 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_27 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7169_1_212 p (nat_lit 1) (ec41470_7169_1_137 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) (ec41470_7169_1_387 p)

private theorem ec41470_7169_1_437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2052) ec41470_7169_1_33 (ec41470_7169_1_287 p) ec41470_7169_1_0 (ec41470_7169_1_127 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 2052) ec41470_7169_1_33 (ec41470_7169_1_287 p) ec41470_7169_1_0 (ec41470_7169_1_193 p) (ec41470_7169_1_127 p) (ec41470_7169_1_303 p)

private theorem ec41470_7169_1_438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2052) ec41470_7169_1_33 (ec41470_7169_1_287 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_193 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_33 ec41470_7169_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7169_1_304 p ec41470_7169_1_0 (ec41470_7169_1_193 p) (ec41470_7169_1_127 p) (ec41470_7169_1_303 p)

private theorem ec41470_7169_1_451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2052) ec41470_7169_1_33 (ec41470_7169_1_287 p)) (ec41470_7169_1_117 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_33 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7169_1_297 p (nat_lit 1) (ec41470_7169_1_117 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2052)) (ec41470_7169_1_437 p)

private theorem ec41470_7169_1_472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_213 p) (Nat.add ec41470_7169_1_80 ec41470_7169_1_45) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_7169_1_213 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec41470_7169_1_30 p)) (ec41470_7169_1_137 p) ec41470_7169_1_80 ec41470_7169_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_7169_1_213 p) (ec41470_7169_1_30 p) ec41470_7169_1_60 (nat_lit 64) (ec41470_7169_1_212 p ec41470_7169_1_1 (ec41470_7169_1_30 p) (ec41470_7169_1_158 p) (ec41470_7169_1_219 p))) (ec41470_7169_1_214 p (nat_lit 1) (ec41470_7169_1_137 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) (ec41470_7169_1_387 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_7169_1_137 p) (ec41470_7169_1_30 p) Bool.false (nat_lit 64) (nat_lit 0) (ec41470_7169_1_135 p))

private theorem ec41470_7169_1_478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84276) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84276) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84276) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)

private theorem ec41470_7169_1_479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84276) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84276) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84276) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_151 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)

private theorem ec41470_7169_1_480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) ec41470_7169_1_151 (ec41470_7169_1_475 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)

private theorem ec41470_7169_1_481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84276) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84276) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84276) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_151 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)

private theorem ec41470_7169_1_483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_7169_1_482 p r)

private theorem ec41470_7169_1_484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_7169_1_482 p r)

private theorem ec41470_7169_1_485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_7169_1_482 p r)

private theorem ec41470_7169_1_486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_7169_1_482 p r)

private theorem ec41470_7169_1_487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_7169_1_482 p r)

private theorem ec41470_7169_1_488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_7169_1_482 p r)

private theorem ec41470_7169_1_489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_7169_1_482 p r)

private theorem ec41470_7169_1_490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_7169_1_482 p r)

private theorem ec41470_7169_1_491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_7169_1_482 p r)

private theorem ec41470_7169_1_494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) ec41470_7169_1_113 ec41470_7169_1_189 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_7169_1_113) (Nat.mul n ec41470_7169_1_189) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_489 p r ec41470_7169_1_113 ec41470_7169_1_189

private theorem ec41470_7169_1_502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_302 p) (Nat.add ec41470_7169_1_70 ec41470_7169_1_71) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_7169_1_302 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec41470_7169_1_117 p)) (ec41470_7169_1_193 p) ec41470_7169_1_70 ec41470_7169_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_7169_1_302 p) (ec41470_7169_1_117 p) ec41470_7169_1_46 (nat_lit 512) (ec41470_7169_1_304 p (nat_lit 1) (ec41470_7169_1_117 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2052)) (ec41470_7169_1_437 p))) (ec41470_7169_1_297 p ec41470_7169_1_0 (ec41470_7169_1_193 p) (ec41470_7169_1_127 p) (ec41470_7169_1_303 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_7169_1_193 p) (ec41470_7169_1_117 p) Bool.false (nat_lit 512) (nat_lit 0) (ec41470_7169_1_190 p))

private theorem ec41470_7169_1_509 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7169_1_154 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_7169_1_31 ec41470_7169_1_210 (Nat.add ec41470_7169_1_82 ec41470_7169_1_100) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7169_1_154 (nat_lit 0) (ec41470_7169_1_43 ec41470_7169_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_7169_1_238) (ec41470_7169_1_244 ec41470_7169_1_4 ec41470_7169_1_154 ec41470_7169_1_75 ec41470_7169_1_239) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_7169_1_238 ec41470_7169_1_82 ec41470_7169_1_100 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_7169_1_238 ec41470_7169_1_69 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_7169_1_238 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7169_1_38 (nat_lit 0) ec41470_7169_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_7169_1_238) (ec41470_7169_1_240 (nat_lit 1) ec41470_7169_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_7169_1_402) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_7169_1_238 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_7169_1_38) ec41470_7169_1_154 ec41470_7169_1_62 ec41470_7169_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_7169_1_238 ec41470_7169_1_38 ec41470_7169_1_52 (nat_lit 10000000000) (ec41470_7169_1_244 (nat_lit 1) ec41470_7169_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_7169_1_402)) (ec41470_7169_1_240 ec41470_7169_1_4 ec41470_7169_1_154 ec41470_7169_1_75 ec41470_7169_1_239) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_7169_1_154 ec41470_7169_1_38 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_7169_1_133)))

private theorem ec41470_7169_1_511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7169_1_30 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7169_1_154 (ec41470_7169_1_30 p) ec41470_7169_1_509 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_7169_1_512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205064241628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205064241628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205064241628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)

private theorem ec41470_7169_1_513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205064241628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205064241628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205064241628) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)

private theorem ec41470_7169_1_514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 205064241628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 205064241628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 205064241628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)

private theorem ec41470_7169_1_515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_194 (ec41470_7169_1_510 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)

private theorem ec41470_7169_1_517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_7169_1_516 p r)

private theorem ec41470_7169_1_518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_7169_1_516 p r)

private theorem ec41470_7169_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_7169_1_516 p r)

private theorem ec41470_7169_1_520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_7169_1_516 p r)

private theorem ec41470_7169_1_521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_7169_1_516 p r)

private theorem ec41470_7169_1_522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_7169_1_516 p r)

private theorem ec41470_7169_1_523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_7169_1_516 p r)

private theorem ec41470_7169_1_524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_7169_1_516 p r)

private theorem ec41470_7169_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec41470_7169_1_516 p r)

private theorem ec41470_7169_1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_7169_1_516 p r)

private theorem ec41470_7169_1_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_7169_1_516 p r)

private theorem ec41470_7169_1_528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7169_1_30 p) ec41470_7169_1_28) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7169_1_94 p).1 (ec41470_7169_1_511 p)

private theorem ec41470_7169_1_529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7169_1_2 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7169_1_30 p) (ec41470_7169_1_2 p) (ec41470_7169_1_511 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_7169_1_2 p) (ec41470_7169_1_30 p) (ec41470_7169_1_42 p))

private theorem ec41470_7169_1_530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_137 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_30 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 64) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_7169_1_137 p) (ec41470_7169_1_30 p) Bool.false (nat_lit 64) (nat_lit 1) (ec41470_7169_1_135 p) ((by decide +kernel))).1 (ec41470_7169_1_511 p)

private theorem ec41470_7169_1_531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7169_1_19) ec41470_7169_1_281 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_7169_1_19)) (Nat.mul n ec41470_7169_1_281) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_524 p r ec41470_7169_1_19 ec41470_7169_1_281

private theorem ec41470_7169_1_532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_193 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_117 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 512) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_7169_1_193 p) (ec41470_7169_1_117 p) Bool.false (nat_lit 512) (nat_lit 1) (ec41470_7169_1_190 p) ((by decide +kernel))).1 (ec41470_7169_1_528 p)

private theorem ec41470_7169_1_534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) ec41470_7169_1_145 (ec41470_7169_1_470 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_478 p r ec41470_7169_1_145 (ec41470_7169_1_153 p) (ec41470_7169_1_470 p r) (ec41470_7169_1_480 p r)

private theorem ec41470_7169_1_536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) ec41470_7169_1_136 (ec41470_7169_1_469 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_478 p r ec41470_7169_1_136 (ec41470_7169_1_21 p r) (ec41470_7169_1_469 p r) (ec41470_7169_1_534 p r)

private theorem ec41470_7169_1_537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) ec41470_7169_1_134 (ec41470_7169_1_466 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_478 p r ec41470_7169_1_134 (ec41470_7169_1_124 p) (ec41470_7169_1_466 p r) (ec41470_7169_1_536 p r)

private theorem ec41470_7169_1_538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_191 (ec41470_7169_1_508 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_191 (ec41470_7169_1_153 p) (ec41470_7169_1_508 p r) (ec41470_7169_1_515 p r)

private theorem ec41470_7169_1_539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_23 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_151 ec41470_7169_1_128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_479 p r ec41470_7169_1_128 (ec41470_7169_1_23 p) (ec41470_7169_1_463 p r) (ec41470_7169_1_537 p r)

private theorem ec41470_7169_1_540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) ec41470_7169_1_128 (ec41470_7169_1_463 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_478 p r ec41470_7169_1_128 (ec41470_7169_1_23 p) (ec41470_7169_1_463 p r) (ec41470_7169_1_537 p r)

private theorem ec41470_7169_1_541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) ec41470_7169_1_125 (ec41470_7169_1_453 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_478 p r ec41470_7169_1_125 (ec41470_7169_1_188 p r) (ec41470_7169_1_453 p) (ec41470_7169_1_540 p r)

private theorem ec41470_7169_1_542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_7169_1_168 p r).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7169_1_193 p) (ec41470_7169_1_9 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 2052) ec41470_7169_1_33 (ec41470_7169_1_287 p) ec41470_7169_1_140 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7169_1_193 p) (nat_lit 0) ec41470_7169_1_67 (ec41470_7169_1_307 p) (ec41470_7169_1_438 p) (nat_lit 0) ((by decide +kernel)) (ec41470_7169_1_350 p Bool.true Bool.false (ec41470_7169_1_326 p Bool.true (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_7169_1_302 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7169_1_117 p) (nat_lit 0) ec41470_7169_1_53 (ec41470_7169_1_306 p) (ec41470_7169_1_451 p) (ec41470_7169_1_528 p))) (ec41470_7169_1_502 p))) (ec41470_7169_1_231 p r)) ((ec41470_7169_1_147 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 260) ec41470_7169_1_27 (ec41470_7169_1_187 p) ec41470_7169_1_148 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7169_1_137 p) (nat_lit 0) ec41470_7169_1_49 (ec41470_7169_1_221 p) (ec41470_7169_1_430 p) (nat_lit 0) ((by decide +kernel)) (ec41470_7169_1_298 p Bool.true Bool.false (ec41470_7169_1_257 p Bool.true (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_7169_1_213 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7169_1_30 p) (nat_lit 0) ec41470_7169_1_61 (ec41470_7169_1_220 p) (ec41470_7169_1_384 p) (ec41470_7169_1_511 p))) (ec41470_7169_1_472 p))))

private theorem ec41470_7169_1_543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7169_1_9 p r) (ec41470_7169_1_150 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_9 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7169_1_150 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_7169_1_172 p r).2.2.2.2.2.2.1 (ec41470_7169_1_542 p r)

private theorem ec41470_7169_1_544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_185 (ec41470_7169_1_507 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_185 (ec41470_7169_1_21 p r) (ec41470_7169_1_507 p r) (ec41470_7169_1_538 p r)

private theorem ec41470_7169_1_545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) ec41470_7169_1_118 (ec41470_7169_1_449 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_478 p r ec41470_7169_1_118 (ec41470_7169_1_202 p) (ec41470_7169_1_449 p) (ec41470_7169_1_541 p r)

private theorem ec41470_7169_1_546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) ec41470_7169_1_110 (ec41470_7169_1_445 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_478 p r ec41470_7169_1_110 (ec41470_7169_1_47 p) (ec41470_7169_1_445 p) (ec41470_7169_1_545 p r)

private theorem ec41470_7169_1_547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) (ec41470_7169_1_47 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_151 ec41470_7169_1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_481 p r ec41470_7169_1_110 (ec41470_7169_1_47 p) (ec41470_7169_1_445 p) (ec41470_7169_1_545 p r)

private theorem ec41470_7169_1_548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 196) (ec41470_7169_1_47 p))) (Nat.mul (nat_lit 196) ec41470_7169_1_234) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_486 p r (ec41470_7169_1_47 p) ec41470_7169_1_234 (nat_lit 196) (ec41470_7169_1_479 p r ec41470_7169_1_110 (ec41470_7169_1_47 p) (ec41470_7169_1_445 p) (ec41470_7169_1_545 p r))

private theorem ec41470_7169_1_549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) ec41470_7169_1_18 ec41470_7169_1_183 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_47 p) ec41470_7169_1_18) (Nat.add ec41470_7169_1_235 ec41470_7169_1_183) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_484 p r (ec41470_7169_1_47 p) ec41470_7169_1_18 ec41470_7169_1_235 ec41470_7169_1_183 (ec41470_7169_1_547 p r)

private theorem ec41470_7169_1_550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) ec41470_7169_1_105 (ec41470_7169_1_439 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_478 p r ec41470_7169_1_105 (ec41470_7169_1_115 p) (ec41470_7169_1_439 p) (ec41470_7169_1_546 p r)

private theorem ec41470_7169_1_551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) (ec41470_7169_1_115 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_151 ec41470_7169_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_481 p r ec41470_7169_1_105 (ec41470_7169_1_115 p) (ec41470_7169_1_439 p) (ec41470_7169_1_546 p r)

private theorem ec41470_7169_1_552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_115 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_151 ec41470_7169_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_479 p r ec41470_7169_1_105 (ec41470_7169_1_115 p) (ec41470_7169_1_439 p) (ec41470_7169_1_546 p r)

private theorem ec41470_7169_1_553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_178 (ec41470_7169_1_505 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_178 (ec41470_7169_1_331 p) (ec41470_7169_1_505 p r) (ec41470_7169_1_544 p r)

private theorem ec41470_7169_1_554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (ec41470_7169_1_331 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_178) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_178 (ec41470_7169_1_331 p) (ec41470_7169_1_505 p r) (ec41470_7169_1_544 p r)

private theorem ec41470_7169_1_555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_331 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_178) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_178 (ec41470_7169_1_331 p) (ec41470_7169_1_505 p r) (ec41470_7169_1_544 p r)

private theorem ec41470_7169_1_556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (ec41470_7169_1_123 p) ec41470_7169_1_199 → @Eq Real (ec41470_7169_1_123 p) (ec41470_7169_1_66 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_245 ec41470_7169_1_199) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_483 p r (ec41470_7169_1_66 p) (ec41470_7169_1_123 p) ec41470_7169_1_245 ec41470_7169_1_199 (ec41470_7169_1_548 p r)

private theorem ec41470_7169_1_557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec41470_7169_1_23 p)) ec41470_7169_1_260 → @Eq Real (ec41470_7169_1_115 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec41470_7169_1_23 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_224 ec41470_7169_1_260) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_485 p r (ec41470_7169_1_115 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec41470_7169_1_23 p)) ec41470_7169_1_224 ec41470_7169_1_260 (ec41470_7169_1_552 p r)

private theorem ec41470_7169_1_558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (ec41470_7169_1_124 p) ec41470_7169_1_255 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_115 p) (ec41470_7169_1_124 p)) (Nat.add ec41470_7169_1_229 ec41470_7169_1_255) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_484 p r (ec41470_7169_1_115 p) (ec41470_7169_1_124 p) ec41470_7169_1_229 ec41470_7169_1_255 (ec41470_7169_1_551 p r)

private theorem ec41470_7169_1_559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) ec41470_7169_1_96 (ec41470_7169_1_434 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_478 p r ec41470_7169_1_96 ec41470_7169_1_19 (ec41470_7169_1_434 p) (ec41470_7169_1_550 p r)

private theorem ec41470_7169_1_560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7169_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_151 ec41470_7169_1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_479 p r ec41470_7169_1_96 ec41470_7169_1_19 (ec41470_7169_1_434 p) (ec41470_7169_1_550 p r)

private theorem ec41470_7169_1_561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) ec41470_7169_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_151 ec41470_7169_1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_481 p r ec41470_7169_1_96 ec41470_7169_1_19 (ec41470_7169_1_434 p) (ec41470_7169_1_550 p r)

private theorem ec41470_7169_1_562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec41470_7169_1_19) (Nat.mul (nat_lit 6) ec41470_7169_1_218) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_489 p r ec41470_7169_1_19 ec41470_7169_1_218 (nat_lit 6) (ec41470_7169_1_561 p r)

private theorem ec41470_7169_1_563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) ec41470_7169_1_19)) (Nat.mul (nat_lit 9) ec41470_7169_1_215) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_486 p r ec41470_7169_1_19 ec41470_7169_1_215 (nat_lit 9) (ec41470_7169_1_560 p r)

private theorem ec41470_7169_1_564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_209 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_151 ec41470_7169_1_93) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_479 p r ec41470_7169_1_93 (ec41470_7169_1_209 p) (ec41470_7169_1_406 p) (ec41470_7169_1_559 p r)

private theorem ec41470_7169_1_565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) ec41470_7169_1_93 (ec41470_7169_1_406 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_478 p r ec41470_7169_1_93 (ec41470_7169_1_209 p) (ec41470_7169_1_406 p) (ec41470_7169_1_559 p r)

private theorem ec41470_7169_1_566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) (ec41470_7169_1_209 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_151 ec41470_7169_1_93) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_481 p r ec41470_7169_1_93 (ec41470_7169_1_209 p) (ec41470_7169_1_406 p) (ec41470_7169_1_559 p r)

private theorem ec41470_7169_1_567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_21 p r) (ec41470_7169_1_202 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_241 ec41470_7169_1_264) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_483 p r (ec41470_7169_1_202 p) (ec41470_7169_1_21 p r) ec41470_7169_1_241 ec41470_7169_1_264 (ec41470_7169_1_479 p r ec41470_7169_1_118 (ec41470_7169_1_202 p) (ec41470_7169_1_449 p) (ec41470_7169_1_541 p r)) (ec41470_7169_1_481 p r ec41470_7169_1_136 (ec41470_7169_1_21 p r) (ec41470_7169_1_469 p r) (ec41470_7169_1_534 p r))

private theorem ec41470_7169_1_568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_241 ec41470_7169_1_264) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_567 p r (ec41470_7169_1_232 p r)

private theorem ec41470_7169_1_569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (ec41470_7169_1_340 p) ec41470_7169_1_318 → @Eq Real (ec41470_7169_1_340 p) (ec41470_7169_1_331 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_320 ec41470_7169_1_318) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_519 p r (ec41470_7169_1_331 p) (ec41470_7169_1_340 p) ec41470_7169_1_320 ec41470_7169_1_318 (ec41470_7169_1_555 p r)

private theorem ec41470_7169_1_570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) ec41470_7169_1_20 ec41470_7169_1_173 → @Eq Real ec41470_7169_1_20 ec41470_7169_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_222 ec41470_7169_1_173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_483 p r ec41470_7169_1_34 ec41470_7169_1_20 ec41470_7169_1_222 ec41470_7169_1_173 (ec41470_7169_1_563 p r)

private theorem ec41470_7169_1_571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) ec41470_7169_1_119 ec41470_7169_1_200 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_209 p) ec41470_7169_1_119) (Nat.add ec41470_7169_1_205 ec41470_7169_1_200) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_484 p r (ec41470_7169_1_209 p) ec41470_7169_1_119 ec41470_7169_1_205 ec41470_7169_1_200 (ec41470_7169_1_566 p r)

private theorem ec41470_7169_1_572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) (ec41470_7169_1_123 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_151 ec41470_7169_1_87) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_481 p r ec41470_7169_1_87 (ec41470_7169_1_123 p) (ec41470_7169_1_370 p) (ec41470_7169_1_565 p r)

private theorem ec41470_7169_1_573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) ec41470_7169_1_87 (ec41470_7169_1_370 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_478 p r ec41470_7169_1_87 (ec41470_7169_1_123 p) (ec41470_7169_1_370 p) (ec41470_7169_1_565 p r)

private theorem ec41470_7169_1_574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_123 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_151 ec41470_7169_1_87) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_479 p r ec41470_7169_1_87 (ec41470_7169_1_123 p) (ec41470_7169_1_370 p) (ec41470_7169_1_565 p r)

private theorem ec41470_7169_1_575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_115 p) (ec41470_7169_1_124 p)) ec41470_7169_1_352 → @Eq Real (ec41470_7169_1_209 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_115 p) (ec41470_7169_1_124 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_206 ec41470_7169_1_352) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_485 p r (ec41470_7169_1_209 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_115 p) (ec41470_7169_1_124 p)) ec41470_7169_1_206 ec41470_7169_1_352 (ec41470_7169_1_564 p r)

private theorem ec41470_7169_1_576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.mul (Nat.succ (nat_lit 49)) ec41470_7169_1_359) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_491 p r ec41470_7169_1_359 Bool.false (nat_lit 49) (ec41470_7169_1_568 p r)

private theorem ec41470_7169_1_577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (ec41470_7169_1_340 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_171) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_171 (ec41470_7169_1_340 p) (ec41470_7169_1_503 p r) (ec41470_7169_1_553 p r)

private theorem ec41470_7169_1_578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_340 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_171) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_171 (ec41470_7169_1_340 p) (ec41470_7169_1_503 p r) (ec41470_7169_1_553 p r)

private theorem ec41470_7169_1_579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_171 (ec41470_7169_1_503 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_171 (ec41470_7169_1_340 p) (ec41470_7169_1_503 p r) (ec41470_7169_1_553 p r)

private theorem ec41470_7169_1_580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7169_1_20) ec41470_7169_1_174 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_123 p) ec41470_7169_1_20)) (Nat.add ec41470_7169_1_198 ec41470_7169_1_174) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_490 p r (ec41470_7169_1_123 p) ec41470_7169_1_20 ec41470_7169_1_198 ec41470_7169_1_174 (ec41470_7169_1_574 p r)

private theorem ec41470_7169_1_581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7169_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_151 ec41470_7169_1_76) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_479 p r ec41470_7169_1_76 ec41470_7169_1_113 (ec41470_7169_1_341 p) (ec41470_7169_1_573 p r)

private theorem ec41470_7169_1_582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) ec41470_7169_1_76 (ec41470_7169_1_341 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_478 p r ec41470_7169_1_76 ec41470_7169_1_113 (ec41470_7169_1_341 p) (ec41470_7169_1_573 p r)

private theorem ec41470_7169_1_583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) ec41470_7169_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_151 ec41470_7169_1_76) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_481 p r ec41470_7169_1_76 ec41470_7169_1_113 (ec41470_7169_1_341 p) (ec41470_7169_1_573 p r)

private theorem ec41470_7169_1_584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) ec41470_7169_1_345 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_361 ec41470_7169_1_345) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_487 p r ec41470_7169_1_361 ec41470_7169_1_345 Bool.false Bool.false (ec41470_7169_1_576 p r)

private theorem ec41470_7169_1_585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_21 p r) (ec41470_7169_1_153 p))) (Nat.add ec41470_7169_1_322 ec41470_7169_1_323) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_523 p r (ec41470_7169_1_21 p r) (ec41470_7169_1_153 p) ec41470_7169_1_322 ec41470_7169_1_323 (ec41470_7169_1_512 p r ec41470_7169_1_185 (ec41470_7169_1_21 p r) (ec41470_7169_1_507 p r) (ec41470_7169_1_538 p r)) (ec41470_7169_1_512 p r ec41470_7169_1_191 (ec41470_7169_1_153 p) (ec41470_7169_1_508 p r) (ec41470_7169_1_515 p r))

private theorem ec41470_7169_1_586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_188 p r) (ec41470_7169_1_175 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_364 ec41470_7169_1_247) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_483 p r (ec41470_7169_1_175 p r) (ec41470_7169_1_188 p r) ec41470_7169_1_364 ec41470_7169_1_247 (ec41470_7169_1_490 p r (ec41470_7169_1_21 p r) (ec41470_7169_1_153 p) ec41470_7169_1_266 ec41470_7169_1_271 (ec41470_7169_1_479 p r ec41470_7169_1_136 (ec41470_7169_1_21 p r) (ec41470_7169_1_469 p r) (ec41470_7169_1_534 p r)) (ec41470_7169_1_479 p r ec41470_7169_1_145 (ec41470_7169_1_153 p) (ec41470_7169_1_470 p r) (ec41470_7169_1_480 p r))) (ec41470_7169_1_481 p r ec41470_7169_1_125 (ec41470_7169_1_188 p r) (ec41470_7169_1_453 p) (ec41470_7169_1_540 p r))

private theorem ec41470_7169_1_587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec41470_7169_1_113) (Nat.mul (nat_lit 1) ec41470_7169_1_189) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_494 p r (nat_lit 1) (ec41470_7169_1_583 p r)

private theorem ec41470_7169_1_588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_7169_1_113) (Nat.mul (nat_lit 100) ec41470_7169_1_189) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_494 p r (nat_lit 100) (ec41470_7169_1_583 p r)

private theorem ec41470_7169_1_589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7169_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_151 ec41470_7169_1_68) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_479 p r ec41470_7169_1_68 ec41470_7169_1_18 (ec41470_7169_1_315 p) (ec41470_7169_1_582 p r)

private theorem ec41470_7169_1_590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) ec41470_7169_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_151 ec41470_7169_1_68) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_481 p r ec41470_7169_1_68 ec41470_7169_1_18 (ec41470_7169_1_315 p) (ec41470_7169_1_582 p r)

private theorem ec41470_7169_1_591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) ec41470_7169_1_68 (ec41470_7169_1_315 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_478 p r ec41470_7169_1_68 ec41470_7169_1_18 (ec41470_7169_1_315 p) (ec41470_7169_1_582 p r)

private theorem ec41470_7169_1_592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) ec41470_7169_1_19 ec41470_7169_1_218 → @Eq Real ec41470_7169_1_19 ec41470_7169_1_113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_192 ec41470_7169_1_218) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_483 p r ec41470_7169_1_113 ec41470_7169_1_19 ec41470_7169_1_192 ec41470_7169_1_218 (ec41470_7169_1_581 p r)

private theorem ec41470_7169_1_593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_142 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_151 ec41470_7169_1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_479 p r ec41470_7169_1_48 (ec41470_7169_1_142 p) (ec41470_7169_1_196 p) (ec41470_7169_1_591 p r)

private theorem ec41470_7169_1_594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) ec41470_7169_1_48 (ec41470_7169_1_196 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_478 p r ec41470_7169_1_48 (ec41470_7169_1_142 p) (ec41470_7169_1_196 p) (ec41470_7169_1_591 p r)

private theorem ec41470_7169_1_595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) (ec41470_7169_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_151 ec41470_7169_1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_481 p r ec41470_7169_1_48 (ec41470_7169_1_142 p) (ec41470_7169_1_196 p) (ec41470_7169_1_591 p r)

private theorem ec41470_7169_1_596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) ec41470_7169_1_36 ec41470_7169_1_225 → @Eq Real ec41470_7169_1_18 ec41470_7169_1_36 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_186 ec41470_7169_1_225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_485 p r ec41470_7169_1_18 ec41470_7169_1_36 ec41470_7169_1_186 ec41470_7169_1_225 (ec41470_7169_1_589 p r)

private theorem ec41470_7169_1_597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (ec41470_7169_1_348 p r) ec41470_7169_1_313 → @LT.lt Real Real.instLT (ec41470_7169_1_340 p) (ec41470_7169_1_348 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_317 ec41470_7169_1_313) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_521 p r (ec41470_7169_1_340 p) (ec41470_7169_1_348 p r) ec41470_7169_1_317 ec41470_7169_1_313 (ec41470_7169_1_578 p r)

private theorem ec41470_7169_1_598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_115 p) (ec41470_7169_1_124 p)) (Nat.add ec41470_7169_1_229 ec41470_7169_1_255) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_558 p r (ec41470_7169_1_481 p r ec41470_7169_1_134 (ec41470_7169_1_124 p) (ec41470_7169_1_466 p r) (ec41470_7169_1_536 p r))

private theorem ec41470_7169_1_599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_23 p) (ec41470_7169_1_47 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_251 ec41470_7169_1_235) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_485 p r (ec41470_7169_1_23 p) (ec41470_7169_1_47 p) ec41470_7169_1_251 ec41470_7169_1_235 (ec41470_7169_1_539 p r) (ec41470_7169_1_547 p r)

private theorem ec41470_7169_1_600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_251 ec41470_7169_1_235) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_599 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_7169_1_2 p) (ec41470_7169_1_30 p) (ec41470_7169_1_42 p))

private theorem ec41470_7169_1_601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) ec41470_7169_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_151 ec41470_7169_1_32) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_481 p r ec41470_7169_1_32 ec41470_7169_1_20 (ec41470_7169_1_163 p) (ec41470_7169_1_594 p r)

private theorem ec41470_7169_1_602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7169_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_151 ec41470_7169_1_32) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_479 p r ec41470_7169_1_32 ec41470_7169_1_20 (ec41470_7169_1_163 p) (ec41470_7169_1_594 p r)

private theorem ec41470_7169_1_603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) ec41470_7169_1_32 (ec41470_7169_1_163 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_478 p r ec41470_7169_1_32 ec41470_7169_1_20 (ec41470_7169_1_163 p) (ec41470_7169_1_594 p r)

private theorem ec41470_7169_1_604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (ec41470_7169_1_188 p r) ec41470_7169_1_299 → @Eq Real (ec41470_7169_1_188 p r) (ec41470_7169_1_175 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_416 ec41470_7169_1_299) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_519 p r (ec41470_7169_1_175 p r) (ec41470_7169_1_188 p r) ec41470_7169_1_416 ec41470_7169_1_299 (ec41470_7169_1_585 p r)

private theorem ec41470_7169_1_605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_142 p))) ec41470_7169_1_179 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec41470_7169_1_482 p r) (ec41470_7169_1_142 p) ec41470_7169_1_179 (ec41470_7169_1_595 p r)

private theorem ec41470_7169_1_606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (ec41470_7169_1_348 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_167) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_167 (ec41470_7169_1_348 p r) (ec41470_7169_1_501 p r) (ec41470_7169_1_579 p r)

private theorem ec41470_7169_1_607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_348 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_167) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_167 (ec41470_7169_1_348 p r) (ec41470_7169_1_501 p r) (ec41470_7169_1_579 p r)

private theorem ec41470_7169_1_608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_167 (ec41470_7169_1_501 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_167 (ec41470_7169_1_348 p r) (ec41470_7169_1_501 p r) (ec41470_7169_1_579 p r)

private theorem ec41470_7169_1_609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (ec41470_7169_1_81 p) ec41470_7169_1_333 → @Eq Real (ec41470_7169_1_142 p) (ec41470_7169_1_81 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_177 ec41470_7169_1_333) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_485 p r (ec41470_7169_1_142 p) (ec41470_7169_1_81 p) ec41470_7169_1_177 ec41470_7169_1_333 (ec41470_7169_1_593 p r)

private theorem ec41470_7169_1_610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.mul (Nat.succ (nat_lit 9749)) ec41470_7169_1_354) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_491 p r ec41470_7169_1_354 Bool.false (nat_lit 9749) (ec41470_7169_1_600 p r)

private theorem ec41470_7169_1_611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) (ec41470_7169_1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_151 ec41470_7169_1_11) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_481 p r ec41470_7169_1_11 (ec41470_7169_1_114 p) ec41470_7169_1_74 (ec41470_7169_1_603 p r)

private theorem ec41470_7169_1_612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) ec41470_7169_1_11 ec41470_7169_1_74 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_478 p r ec41470_7169_1_11 (ec41470_7169_1_114 p) ec41470_7169_1_74 (ec41470_7169_1_603 p r)

private theorem ec41470_7169_1_613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_114 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_151 ec41470_7169_1_11) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_479 p r ec41470_7169_1_11 (ec41470_7169_1_114 p) ec41470_7169_1_74 (ec41470_7169_1_603 p r)

private theorem ec41470_7169_1_614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (ec41470_7169_1_153 p) ec41470_7169_1_269 → @Eq Real (ec41470_7169_1_153 p) (ec41470_7169_1_149 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_179 ec41470_7169_1_269) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_483 p r (ec41470_7169_1_149 p) (ec41470_7169_1_153 p) ec41470_7169_1_179 ec41470_7169_1_269 (ec41470_7169_1_605 p r)

private theorem ec41470_7169_1_615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7169_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_151 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_479 p r (nat_lit 1) ec41470_7169_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84276)) (ec41470_7169_1_612 p r)

private theorem ec41470_7169_1_616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r)) ec41470_7169_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_151 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_481 p r (nat_lit 1) ec41470_7169_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84276)) (ec41470_7169_1_612 p r)

private theorem ec41470_7169_1_617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_115 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec41470_7169_1_23 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_224 ec41470_7169_1_260) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_557 p r (ec41470_7169_1_489 p r (ec41470_7169_1_23 p) ec41470_7169_1_252 (nat_lit 200) (ec41470_7169_1_481 p r ec41470_7169_1_128 (ec41470_7169_1_23 p) (ec41470_7169_1_463 p r) (ec41470_7169_1_537 p r)))

private theorem ec41470_7169_1_618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_224 ec41470_7169_1_260) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_617 p r (ec41470_7169_1_88 p).2.1

private theorem ec41470_7169_1_619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_314 p r) ec41470_7169_1_19) ec41470_7169_1_383 → @Eq Real (ec41470_7169_1_348 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_314 p r) ec41470_7169_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_312 ec41470_7169_1_383) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_517 p r (ec41470_7169_1_348 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_314 p r) ec41470_7169_1_19) ec41470_7169_1_312 ec41470_7169_1_383 (ec41470_7169_1_607 p r)

private theorem ec41470_7169_1_620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_7169_1_38)) (Nat.mul (nat_lit 69) ec41470_7169_1_162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_486 p r ec41470_7169_1_38 ec41470_7169_1_162 (nat_lit 69) (ec41470_7169_1_615 p r)

private theorem ec41470_7169_1_621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.mul (Nat.succ (nat_lit 49)) ec41470_7169_1_355) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_491 p r ec41470_7169_1_355 Bool.false (nat_lit 49) (ec41470_7169_1_618 p r)

private theorem ec41470_7169_1_622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (ec41470_7169_1_188 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_161) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_161 (ec41470_7169_1_188 p r) (ec41470_7169_1_499 p r) (ec41470_7169_1_608 p r)

private theorem ec41470_7169_1_623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_188 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_161) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_161 (ec41470_7169_1_188 p r) (ec41470_7169_1_499 p r) (ec41470_7169_1_608 p r)

private theorem ec41470_7169_1_624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_161 (ec41470_7169_1_499 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_161 (ec41470_7169_1_188 p r) (ec41470_7169_1_499 p r) (ec41470_7169_1_608 p r)

private theorem ec41470_7169_1_625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7169_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add (nat_lit 0) ec41470_7169_1_160) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_488 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7169_1_38 (nat_lit 0) ec41470_7169_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_7169_1_482 p r)) (ec41470_7169_1_616 p r)

private theorem ec41470_7169_1_626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add (nat_lit 0) ec41470_7169_1_160) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_625 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec41470_7169_1_627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_153 p) (ec41470_7169_1_149 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_179 ec41470_7169_1_269) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_614 p r (ec41470_7169_1_481 p r ec41470_7169_1_145 (ec41470_7169_1_153 p) (ec41470_7169_1_470 p r) (ec41470_7169_1_480 p r))

private theorem ec41470_7169_1_628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_179 ec41470_7169_1_269) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_627 p r (ec41470_7169_1_146 p)

private theorem ec41470_7169_1_629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) ec41470_7169_1_122 ec41470_7169_1_195 → @LT.lt Real Real.instLT ec41470_7169_1_57 ec41470_7169_1_122 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_166 ec41470_7169_1_195) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_488 p r ec41470_7169_1_57 ec41470_7169_1_122 ec41470_7169_1_166 ec41470_7169_1_195 (ec41470_7169_1_620 p r)

private theorem ec41470_7169_1_630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.mul (Nat.succ (nat_lit 68)) ec41470_7169_1_170) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_491 p r ec41470_7169_1_170 Bool.true (nat_lit 68) (ec41470_7169_1_626 p r)

private theorem ec41470_7169_1_631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.mul (Nat.succ (nat_lit 49)) ec41470_7169_1_346) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_491 p r ec41470_7169_1_346 Bool.false (nat_lit 49) (ec41470_7169_1_628 p r)

private theorem ec41470_7169_1_632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7169_1_188 p r))) (Nat.mul (nat_lit 65536) ec41470_7169_1_301) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_524 p r (ec41470_7169_1_188 p r) ec41470_7169_1_301 (nat_lit 65536) (ec41470_7169_1_623 p r)

private theorem ec41470_7169_1_633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_181 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_152 (ec41470_7169_1_181 p r) (ec41470_7169_1_495 p r) (ec41470_7169_1_624 p r)

private theorem ec41470_7169_1_634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (ec41470_7169_1_181 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_152 (ec41470_7169_1_181 p r) (ec41470_7169_1_495 p r) (ec41470_7169_1_624 p r)

private theorem ec41470_7169_1_635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_152 (ec41470_7169_1_495 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_152 (ec41470_7169_1_181 p r) (ec41470_7169_1_495 p r) (ec41470_7169_1_624 p r)

private theorem ec41470_7169_1_636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_364 ec41470_7169_1_247) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_586 p r (ec41470_7169_1_543 p r)

private theorem ec41470_7169_1_637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.mul (Nat.succ (nat_lit 49)) ec41470_7169_1_417) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_491 p r ec41470_7169_1_417 Bool.false (nat_lit 49) (ec41470_7169_1_636 p r)

private theorem ec41470_7169_1_638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_124 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_114 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_258 ec41470_7169_1_165) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_485 p r (ec41470_7169_1_124 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_114 p)) ec41470_7169_1_258 ec41470_7169_1_165 (ec41470_7169_1_479 p r ec41470_7169_1_134 (ec41470_7169_1_124 p) (ec41470_7169_1_466 p r) (ec41470_7169_1_536 p r)) (ec41470_7169_1_613 p r)

private theorem ec41470_7169_1_639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_181 p r) ec41470_7169_1_56) ec41470_7169_1_371 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7169_1_188 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_181 p r) ec41470_7169_1_56) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_311 ec41470_7169_1_371) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_521 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7169_1_188 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_181 p r) ec41470_7169_1_56) ec41470_7169_1_311 ec41470_7169_1_371 (ec41470_7169_1_632 p r)

private theorem ec41470_7169_1_640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_258 ec41470_7169_1_165) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_638 p r (ec41470_7169_1_116 p).1

private theorem ec41470_7169_1_641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) ec41470_7169_1_56 ec41470_7169_1_230 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_181 p r) ec41470_7169_1_56) (Nat.add ec41470_7169_1_295 ec41470_7169_1_230) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_527 p r (ec41470_7169_1_181 p r) ec41470_7169_1_56 ec41470_7169_1_295 ec41470_7169_1_230 (ec41470_7169_1_634 p r)

private theorem ec41470_7169_1_642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.mul (Nat.succ (nat_lit 49)) ec41470_7169_1_339) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_491 p r ec41470_7169_1_339 Bool.false (nat_lit 49) (ec41470_7169_1_640 p r)

private theorem ec41470_7169_1_643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_47 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_141) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_141 (ec41470_7169_1_47 p) (ec41470_7169_1_493 p r) (ec41470_7169_1_635 p r)

private theorem ec41470_7169_1_644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (ec41470_7169_1_47 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_141) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_141 (ec41470_7169_1_47 p) (ec41470_7169_1_493 p r) (ec41470_7169_1_635 p r)

private theorem ec41470_7169_1_645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_141 (ec41470_7169_1_493 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_141 (ec41470_7169_1_47 p) (ec41470_7169_1_493 p r) (ec41470_7169_1_635 p r)

private theorem ec41470_7169_1_646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_123 p) (ec41470_7169_1_66 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_245 ec41470_7169_1_199) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_556 p r (ec41470_7169_1_572 p r)

private theorem ec41470_7169_1_647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_245 ec41470_7169_1_199) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_646 p r (ec41470_7169_1_95 p)

private theorem ec41470_7169_1_648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) ec41470_7169_1_349 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_343 ec41470_7169_1_349) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_487 p r ec41470_7169_1_343 ec41470_7169_1_349 Bool.false Bool.false (ec41470_7169_1_642 p r)

private theorem ec41470_7169_1_649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec41470_7169_1_23 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_262 ec41470_7169_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_483 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec41470_7169_1_23 p)) (ec41470_7169_1_114 p) ec41470_7169_1_262 ec41470_7169_1_169 (ec41470_7169_1_486 p r (ec41470_7169_1_23 p) ec41470_7169_1_251 (nat_lit 5) (ec41470_7169_1_539 p r)) (ec41470_7169_1_611 p r)

private theorem ec41470_7169_1_650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_262 ec41470_7169_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_649 p r (ec41470_7169_1_89 p).2.1

private theorem ec41470_7169_1_651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.mul (Nat.succ (nat_lit 49)) ec41470_7169_1_344) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_491 p r ec41470_7169_1_344 Bool.false (nat_lit 49) (ec41470_7169_1_647 p r)

private theorem ec41470_7169_1_652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_47 p) ec41470_7169_1_18) (Nat.add ec41470_7169_1_235 ec41470_7169_1_183) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_549 p r (ec41470_7169_1_590 p r)

private theorem ec41470_7169_1_653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.mul (Nat.succ (nat_lit 49)) ec41470_7169_1_338) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_491 p r ec41470_7169_1_338 Bool.false (nat_lit 49) (ec41470_7169_1_650 p r)

private theorem ec41470_7169_1_654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 196) (ec41470_7169_1_47 p))) (Nat.mul (nat_lit 196) ec41470_7169_1_293) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_524 p r (ec41470_7169_1_47 p) ec41470_7169_1_293 (nat_lit 196) (ec41470_7169_1_643 p r)

private theorem ec41470_7169_1_655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) ec41470_7169_1_18 ec41470_7169_1_248 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_47 p) ec41470_7169_1_18) (Nat.add ec41470_7169_1_292 ec41470_7169_1_248) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_527 p r (ec41470_7169_1_47 p) ec41470_7169_1_18 ec41470_7169_1_292 ec41470_7169_1_248 (ec41470_7169_1_644 p r)

private theorem ec41470_7169_1_656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_7169_1_19 ec41470_7169_1_113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_192 ec41470_7169_1_218) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_592 p r (ec41470_7169_1_561 p r)

private theorem ec41470_7169_1_657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_192 ec41470_7169_1_218) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_656 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_7169_1_658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_202 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_139 (ec41470_7169_1_202 p) (ec41470_7169_1_476 p r) (ec41470_7169_1_645 p r)

private theorem ec41470_7169_1_659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (ec41470_7169_1_202 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_139 (ec41470_7169_1_202 p) (ec41470_7169_1_476 p r) (ec41470_7169_1_645 p r)

private theorem ec41470_7169_1_660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_139 (ec41470_7169_1_476 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_139 (ec41470_7169_1_202 p) (ec41470_7169_1_476 p r) (ec41470_7169_1_645 p r)

private theorem ec41470_7169_1_661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) ec41470_7169_1_335 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_342 ec41470_7169_1_335) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_487 p r ec41470_7169_1_342 ec41470_7169_1_335 Bool.false Bool.false (ec41470_7169_1_653 p r)

private theorem ec41470_7169_1_662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_340 p) (ec41470_7169_1_331 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_320 ec41470_7169_1_318) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_569 p r (ec41470_7169_1_577 p r)

private theorem ec41470_7169_1_663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_320 ec41470_7169_1_318) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_662 p r (ec41470_7169_1_334 p).2

private theorem ec41470_7169_1_664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.mul (Nat.succ (nat_lit 149)) ec41470_7169_1_328) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_491 p r ec41470_7169_1_328 Bool.false (nat_lit 149) (ec41470_7169_1_657 p r)

private theorem ec41470_7169_1_665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec41470_7169_1_204 p))) (Nat.mul (nat_lit 2) ec41470_7169_1_267) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 205064241628) ec41470_7169_1_194 (Nat.add (Nat.add ec41470_7169_1_533 ec41470_7169_1_535) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec41470_7169_1_267) ec41470_7169_1_295)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (Nat.add ec41470_7169_1_533 ec41470_7169_1_535) s → @LE.le Real Real.instLE (ec41470_7169_1_181 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec41470_7169_1_204 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) (Nat.add ec41470_7169_1_533 ec41470_7169_1_535) (ec41470_7169_1_181 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec41470_7169_1_204 p)) ec41470_7169_1_295 (Nat.mul (nat_lit 2) ec41470_7169_1_267) (ec41470_7169_1_634 p r)

private theorem ec41470_7169_1_666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (ec41470_7169_1_123 p) ec41470_7169_1_263 → @Eq Real (ec41470_7169_1_123 p) (ec41470_7169_1_66 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_294 ec41470_7169_1_263) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_519 p r (ec41470_7169_1_66 p) (ec41470_7169_1_123 p) ec41470_7169_1_294 ec41470_7169_1_263 (ec41470_7169_1_654 p r)

private theorem ec41470_7169_1_667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_7169_1_18 ec41470_7169_1_36 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_186 ec41470_7169_1_225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_596 p r (ec41470_7169_1_562 p r)

private theorem ec41470_7169_1_668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_186 ec41470_7169_1_225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_667 p r ec41470_7169_1_58

private theorem ec41470_7169_1_669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) ec41470_7169_1_356 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_336 ec41470_7169_1_356) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_487 p r ec41470_7169_1_336 ec41470_7169_1_356 Bool.false Bool.false (ec41470_7169_1_664 p r)

private theorem ec41470_7169_1_670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_209 p) ec41470_7169_1_119) (Nat.add ec41470_7169_1_205 ec41470_7169_1_200) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_571 p r (ec41470_7169_1_587 p r)

private theorem ec41470_7169_1_671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (ec41470_7169_1_21 p r) ec41470_7169_1_321 → @Eq Real (ec41470_7169_1_21 p r) (ec41470_7169_1_202 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_288 ec41470_7169_1_321) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_519 p r (ec41470_7169_1_202 p) (ec41470_7169_1_21 p r) ec41470_7169_1_288 ec41470_7169_1_321 (ec41470_7169_1_658 p r)

private theorem ec41470_7169_1_672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 99)) ec41470_7169_1_412) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_412 Bool.false (nat_lit 99) (ec41470_7169_1_663 p r)

private theorem ec41470_7169_1_673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.mul (Nat.succ (nat_lit 49)) ec41470_7169_1_330) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_491 p r ec41470_7169_1_330 Bool.false (nat_lit 49) (ec41470_7169_1_668 p r)

private theorem ec41470_7169_1_674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_132 (ec41470_7169_1_474 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_132 ec41470_7169_1_16 (ec41470_7169_1_474 p r) (ec41470_7169_1_660 p r)

private theorem ec41470_7169_1_675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7169_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_132) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_132 ec41470_7169_1_16 (ec41470_7169_1_474 p r) (ec41470_7169_1_660 p r)

private theorem ec41470_7169_1_676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) ec41470_7169_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_132) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_132 ec41470_7169_1_16 (ec41470_7169_1_474 p r) (ec41470_7169_1_660 p r)

private theorem ec41470_7169_1_677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_209 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_115 p) (ec41470_7169_1_124 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_206 ec41470_7169_1_352) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_575 p r (ec41470_7169_1_598 p r)

private theorem ec41470_7169_1_678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_7169_1_20 ec41470_7169_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_222 ec41470_7169_1_173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_570 p r (ec41470_7169_1_601 p r)

private theorem ec41470_7169_1_679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_222 ec41470_7169_1_173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_678 p r ec41470_7169_1_59

private theorem ec41470_7169_1_680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.mul (Nat.succ (nat_lit 49)) ec41470_7169_1_324) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_491 p r ec41470_7169_1_324 Bool.false (nat_lit 49) (ec41470_7169_1_679 p r)

private theorem ec41470_7169_1_681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_7169_1_16)) (Nat.mul (nat_lit 10) ec41470_7169_1_282) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_524 p r ec41470_7169_1_16 ec41470_7169_1_282 (nat_lit 10) (ec41470_7169_1_675 p r)

private theorem ec41470_7169_1_682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_7169_1_16) (Nat.mul (nat_lit 256) ec41470_7169_1_286) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_518 p r ec41470_7169_1_16 ec41470_7169_1_286 (nat_lit 256) (ec41470_7169_1_676 p r)

private theorem ec41470_7169_1_683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_123 p) ec41470_7169_1_20)) (Nat.add ec41470_7169_1_198 ec41470_7169_1_174) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_580 p r (ec41470_7169_1_602 p r)

private theorem ec41470_7169_1_684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_390 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_413 ec41470_7169_1_390) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_413 ec41470_7169_1_390 Bool.false Bool.false (ec41470_7169_1_672 p r)

private theorem ec41470_7169_1_685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) ec41470_7169_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_129) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_129 ec41470_7169_1_19 (ec41470_7169_1_473 p r) (ec41470_7169_1_674 p r)

private theorem ec41470_7169_1_686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_129 (ec41470_7169_1_473 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_129 ec41470_7169_1_19 (ec41470_7169_1_473 p r) (ec41470_7169_1_674 p r)

private theorem ec41470_7169_1_687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7169_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_129) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_129 ec41470_7169_1_19 (ec41470_7169_1_473 p r) (ec41470_7169_1_674 p r)

private theorem ec41470_7169_1_688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) ec41470_7169_1_386 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_327 ec41470_7169_1_386) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_487 p r ec41470_7169_1_327 ec41470_7169_1_386 Bool.false Bool.false (ec41470_7169_1_680 p r)

private theorem ec41470_7169_1_689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_482 p r) (ec41470_7169_1_202 p) ec41470_7169_1_246 → @Eq Real (ec41470_7169_1_202 p) (ec41470_7169_1_131 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_316 ec41470_7169_1_246) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_483 p r (ec41470_7169_1_131 p) (ec41470_7169_1_202 p) ec41470_7169_1_316 ec41470_7169_1_246 (ec41470_7169_1_683 p r)

private theorem ec41470_7169_1_690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) ec41470_7169_1_17 ec41470_7169_1_233 → @Eq Real ec41470_7169_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_7169_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_290 ec41470_7169_1_233) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_519 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_7169_1_16) ec41470_7169_1_17 ec41470_7169_1_290 ec41470_7169_1_233 (ec41470_7169_1_681 p r)

private theorem ec41470_7169_1_691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_7169_1_340 p) (ec41470_7169_1_348 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_317 ec41470_7169_1_313) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_597 p r (ec41470_7169_1_606 p r)

private theorem ec41470_7169_1_692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_206 ec41470_7169_1_352) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_677 p r ((ec41470_7169_1_184 p).2.2.2.2.2.2.2.2.2.2.1 ((ec41470_7169_1_184 p).1 ((ec41470_7169_1_88 p).1 (ec41470_7169_1_529 p)) ((ec41470_7169_1_116 p).2.1 ((ec41470_7169_1_89 p).1 (ec41470_7169_1_529 p)))))

private theorem ec41470_7169_1_693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_7169_1_19)) (Nat.mul (nat_lit 10) ec41470_7169_1_281) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_531 p r (nat_lit 10) (ec41470_7169_1_687 p r)

private theorem ec41470_7169_1_694 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) ec41470_7169_1_19)) (Nat.mul (nat_lit 9) ec41470_7169_1_281) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_531 p r (nat_lit 9) (ec41470_7169_1_687 p r)

private theorem ec41470_7169_1_695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec41470_7169_1_19) (Nat.mul (nat_lit 6) ec41470_7169_1_280) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_518 p r ec41470_7169_1_19 ec41470_7169_1_280 (nat_lit 6) (ec41470_7169_1_685 p r)

private theorem ec41470_7169_1_696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_126 (ec41470_7169_1_468 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_126 ec41470_7169_1_164 (ec41470_7169_1_468 p r) (ec41470_7169_1_686 p r)

private theorem ec41470_7169_1_697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) ec41470_7169_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_126) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_126 ec41470_7169_1_164 (ec41470_7169_1_468 p r) (ec41470_7169_1_686 p r)

private theorem ec41470_7169_1_698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7169_1_164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_126) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_126 ec41470_7169_1_164 (ec41470_7169_1_468 p r) (ec41470_7169_1_686 p r)

private theorem ec41470_7169_1_699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.mul (Nat.succ (nat_lit 49)) ec41470_7169_1_403) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_491 p r ec41470_7169_1_403 Bool.false (nat_lit 49) (ec41470_7169_1_692 p r)

private theorem ec41470_7169_1_700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_7169_1_57 ec41470_7169_1_122 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_166 ec41470_7169_1_195) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_629 p r (ec41470_7169_1_588 p r)

private theorem ec41470_7169_1_701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_166 ec41470_7169_1_195) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_700 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_7169_1_702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) ec41470_7169_1_20 ec41470_7169_1_227 → @Eq Real ec41470_7169_1_20 ec41470_7169_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_284 ec41470_7169_1_227) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_519 p r ec41470_7169_1_34 ec41470_7169_1_20 ec41470_7169_1_284 ec41470_7169_1_227 (ec41470_7169_1_694 p r)

private theorem ec41470_7169_1_703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7169_1_17) ec41470_7169_1_236 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_7169_1_39 ec41470_7169_1_17)) (Nat.add ec41470_7169_1_283 ec41470_7169_1_236) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_523 p r ec41470_7169_1_39 ec41470_7169_1_17 ec41470_7169_1_283 ec41470_7169_1_236 (ec41470_7169_1_693 p r)

private theorem ec41470_7169_1_704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) ec41470_7169_1_418 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_404 ec41470_7169_1_418) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_487 p r ec41470_7169_1_404 ec41470_7169_1_418 Bool.false Bool.false (ec41470_7169_1_699 p r)

private theorem ec41470_7169_1_705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (ec41470_7169_1_47 p) ec41470_7169_1_292 → @LE.le Real Real.instLE ec41470_7169_1_164 (ec41470_7169_1_47 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_277 ec41470_7169_1_292) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_526 p r ec41470_7169_1_164 (ec41470_7169_1_47 p) ec41470_7169_1_277 ec41470_7169_1_292 (ec41470_7169_1_698 p r)

private theorem ec41470_7169_1_706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) ec41470_7169_1_357 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_310 ec41470_7169_1_357) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_487 p r ec41470_7169_1_310 ec41470_7169_1_357 Bool.true Bool.false (ec41470_7169_1_701 p r)

private theorem ec41470_7169_1_707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (ec41470_7169_1_300 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_121 (ec41470_7169_1_300 p r) (ec41470_7169_1_459 p r) (ec41470_7169_1_696 p r)

private theorem ec41470_7169_1_708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_300 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_121 (ec41470_7169_1_300 p r) (ec41470_7169_1_459 p r) (ec41470_7169_1_696 p r)

private theorem ec41470_7169_1_709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_121 (ec41470_7169_1_459 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_121 (ec41470_7169_1_300 p r) (ec41470_7169_1_459 p r) (ec41470_7169_1_696 p r)

private theorem ec41470_7169_1_710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_188 p r) (ec41470_7169_1_175 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_416 ec41470_7169_1_299) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_604 p r (ec41470_7169_1_622 p r)

private theorem ec41470_7169_1_711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_21 p r) (ec41470_7169_1_202 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_288 ec41470_7169_1_321) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_671 p r (ec41470_7169_1_514 p r ec41470_7169_1_185 (ec41470_7169_1_21 p r) (ec41470_7169_1_507 p r) (ec41470_7169_1_538 p r))

private theorem ec41470_7169_1_712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_288 ec41470_7169_1_321) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_711 p r (ec41470_7169_1_232 p r)

private theorem ec41470_7169_1_713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_7169_1_188 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_209 p) ec41470_7169_1_119) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_250 ec41470_7169_1_329) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_7169_1_482 p r) (ec41470_7169_1_188 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_209 p) ec41470_7169_1_119) ec41470_7169_1_250 ec41470_7169_1_329 (ec41470_7169_1_479 p r ec41470_7169_1_125 (ec41470_7169_1_188 p r) (ec41470_7169_1_453 p) (ec41470_7169_1_540 p r)) (ec41470_7169_1_670 p r)

private theorem ec41470_7169_1_714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_181 p r)) ec41470_7169_1_296 → @Eq Real (ec41470_7169_1_300 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_181 p r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_274 ec41470_7169_1_296) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_517 p r (ec41470_7169_1_300 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_181 p r)) ec41470_7169_1_274 ec41470_7169_1_296 (ec41470_7169_1_708 p r)

private theorem ec41470_7169_1_715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_112 (ec41470_7169_1_450 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_112 (ec41470_7169_1_314 p r) (ec41470_7169_1_450 p) (ec41470_7169_1_709 p r)

private theorem ec41470_7169_1_716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (ec41470_7169_1_314 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_112 (ec41470_7169_1_314 p r) (ec41470_7169_1_450 p) (ec41470_7169_1_709 p r)

private theorem ec41470_7169_1_717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_314 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_112 (ec41470_7169_1_314 p r) (ec41470_7169_1_450 p) (ec41470_7169_1_709 p r)

private theorem ec41470_7169_1_718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 3276799)) ec41470_7169_1_405) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_405 Bool.false (nat_lit 3276799) (ec41470_7169_1_712 p r)

private theorem ec41470_7169_1_719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) ec41470_7169_1_19 ec41470_7169_1_280 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_314 p r) ec41470_7169_1_19) (Nat.add ec41470_7169_1_272 ec41470_7169_1_280) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_527 p r (ec41470_7169_1_314 p r) ec41470_7169_1_19 ec41470_7169_1_272 ec41470_7169_1_280 (ec41470_7169_1_716 p r)

private theorem ec41470_7169_1_720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (ec41470_7169_1_300 p r) ec41470_7169_1_275 → @Eq Real (ec41470_7169_1_314 p r) (ec41470_7169_1_300 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_273 ec41470_7169_1_275) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_517 p r (ec41470_7169_1_314 p r) (ec41470_7169_1_300 p r) ec41470_7169_1_273 ec41470_7169_1_275 (ec41470_7169_1_717 p r)

private theorem ec41470_7169_1_721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_103 (ec41470_7169_1_435 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_103 (ec41470_7169_1_276 p) (ec41470_7169_1_435 p) (ec41470_7169_1_715 p r)

private theorem ec41470_7169_1_722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_103 (ec41470_7169_1_276 p) (ec41470_7169_1_435 p) (ec41470_7169_1_715 p r)

private theorem ec41470_7169_1_723 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (ec41470_7169_1_276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_103 (ec41470_7169_1_276 p) (ec41470_7169_1_435 p) (ec41470_7169_1_715 p r)

private theorem ec41470_7169_1_724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_361 ec41470_7169_1_345) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_584 p r (ec41470_7169_1_651 p r)

private theorem ec41470_7169_1_725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_202 p) (ec41470_7169_1_131 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_316 ec41470_7169_1_246) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_689 p r (ec41470_7169_1_481 p r ec41470_7169_1_118 (ec41470_7169_1_202 p) (ec41470_7169_1_449 p) (ec41470_7169_1_541 p r))

private theorem ec41470_7169_1_726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_448 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_407 ec41470_7169_1_448) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_407 ec41470_7169_1_448 Bool.false Bool.false (ec41470_7169_1_718 p r)

private theorem ec41470_7169_1_727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) ec41470_7169_1_427 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_433 ec41470_7169_1_427) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_487 p r ec41470_7169_1_433 ec41470_7169_1_427 Bool.false Bool.false (ec41470_7169_1_724 p r)

private theorem ec41470_7169_1_728 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_276 p))) ec41470_7169_1_270 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_525 p r (ec41470_7169_1_276 p) ec41470_7169_1_270 (ec41470_7169_1_723 p r)

private theorem ec41470_7169_1_729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_97 (ec41470_7169_1_409 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_97 (ec41470_7169_1_204 p) (ec41470_7169_1_409 p) (ec41470_7169_1_721 p r)

private theorem ec41470_7169_1_730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_204 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_97 (ec41470_7169_1_204 p) (ec41470_7169_1_409 p) (ec41470_7169_1_721 p r)

private theorem ec41470_7169_1_731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (ec41470_7169_1_204 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_97 (ec41470_7169_1_204 p) (ec41470_7169_1_409 p) (ec41470_7169_1_721 p r)

private theorem ec41470_7169_1_732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (ec41470_7169_1_204 p) ec41470_7169_1_265 → @Eq Real (ec41470_7169_1_276 p) (ec41470_7169_1_204 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_268 ec41470_7169_1_265) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_517 p r (ec41470_7169_1_276 p) (ec41470_7169_1_204 p) ec41470_7169_1_268 ec41470_7169_1_265 (ec41470_7169_1_722 p r)

private theorem ec41470_7169_1_733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_316 ec41470_7169_1_246) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_725 p r (ec41470_7169_1_532 p)

private theorem ec41470_7169_1_734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_142 p) (ec41470_7169_1_81 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_177 ec41470_7169_1_333) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_609 p r (ec41470_7169_1_652 p r)

private theorem ec41470_7169_1_735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.mul (Nat.succ (nat_lit 49)) ec41470_7169_1_389) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_491 p r ec41470_7169_1_389 Bool.false (nat_lit 49) (ec41470_7169_1_733 p r)

private theorem ec41470_7169_1_736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_416 ec41470_7169_1_299) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_710 p r (ec41470_7169_1_543 p r)

private theorem ec41470_7169_1_737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec41470_7169_1_204 p))) (Nat.mul (nat_lit 2) ec41470_7169_1_267) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_524 p r (ec41470_7169_1_204 p) ec41470_7169_1_267 (nat_lit 2) (ec41470_7169_1_730 p r)

private theorem ec41470_7169_1_738 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_91 (ec41470_7169_1_372 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_91 (ec41470_7169_1_123 p) (ec41470_7169_1_372 p) (ec41470_7169_1_729 p r)

private theorem ec41470_7169_1_739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (ec41470_7169_1_123 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_91) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_91 (ec41470_7169_1_123 p) (ec41470_7169_1_372 p) (ec41470_7169_1_729 p r)

private theorem ec41470_7169_1_740 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_123 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_91) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_91 (ec41470_7169_1_123 p) (ec41470_7169_1_372 p) (ec41470_7169_1_729 p r)

private theorem ec41470_7169_1_741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (ec41470_7169_1_331 p) ec41470_7169_1_319 → @Eq Real (ec41470_7169_1_331 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_276 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_270 ec41470_7169_1_319) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_519 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_276 p)) (ec41470_7169_1_331 p) ec41470_7169_1_270 ec41470_7169_1_319 (ec41470_7169_1_728 p r)

private theorem ec41470_7169_1_742 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_177 ec41470_7169_1_333) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_734 p r (ec41470_7169_1_530 p)

private theorem ec41470_7169_1_743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) ec41470_7169_1_452 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_391 ec41470_7169_1_452) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_487 p r ec41470_7169_1_391 ec41470_7169_1_452 Bool.false Bool.false (ec41470_7169_1_735 p r)

private theorem ec41470_7169_1_744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.mul (Nat.succ (nat_lit 49)) ec41470_7169_1_381) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_491 p r ec41470_7169_1_381 Bool.false (nat_lit 49) (ec41470_7169_1_742 p r)

private theorem ec41470_7169_1_745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 3276799)) ec41470_7169_1_440) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_440 Bool.false (nat_lit 3276799) (ec41470_7169_1_736 p r)

private theorem ec41470_7169_1_746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_85 (ec41470_7169_1_337 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_85 ec41470_7169_1_113 (ec41470_7169_1_337 p) (ec41470_7169_1_738 p r)

private theorem ec41470_7169_1_747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7169_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_85) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_85 ec41470_7169_1_113 (ec41470_7169_1_337 p) (ec41470_7169_1_738 p r)

private theorem ec41470_7169_1_748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) ec41470_7169_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_85) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_85 ec41470_7169_1_113 (ec41470_7169_1_337 p) (ec41470_7169_1_738 p r)

private theorem ec41470_7169_1_749 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7169_1_20) ec41470_7169_1_223 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_123 p) ec41470_7169_1_20)) (Nat.add ec41470_7169_1_256 ec41470_7169_1_223) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_523 p r (ec41470_7169_1_123 p) ec41470_7169_1_20 ec41470_7169_1_256 ec41470_7169_1_223 (ec41470_7169_1_740 p r)

private theorem ec41470_7169_1_750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_343 ec41470_7169_1_349) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_648 p r (ec41470_7169_1_631 p r)

private theorem ec41470_7169_1_751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) ec41470_7169_1_424 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_426 ec41470_7169_1_424) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_487 p r ec41470_7169_1_426 ec41470_7169_1_424 Bool.false Bool.false (ec41470_7169_1_750 p r)

private theorem ec41470_7169_1_752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_7169_1_113)) (Nat.mul (nat_lit 594) ec41470_7169_1_254) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_524 p r ec41470_7169_1_113 ec41470_7169_1_254 (nat_lit 594) (ec41470_7169_1_747 p r)

private theorem ec41470_7169_1_753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_7169_1_113) (Nat.mul (nat_lit 100) ec41470_7169_1_253) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_518 p r ec41470_7169_1_113 ec41470_7169_1_253 (nat_lit 100) (ec41470_7169_1_748 p r)

private theorem ec41470_7169_1_754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) ec41470_7169_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_79 ec41470_7169_1_18 (ec41470_7169_1_305 p) (ec41470_7169_1_746 p r)

private theorem ec41470_7169_1_755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7169_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_79 ec41470_7169_1_18 (ec41470_7169_1_305 p) (ec41470_7169_1_746 p r)

private theorem ec41470_7169_1_756 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_79 (ec41470_7169_1_305 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_79 ec41470_7169_1_18 (ec41470_7169_1_305 p) (ec41470_7169_1_746 p r)

private theorem ec41470_7169_1_757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) ec41470_7169_1_19 ec41470_7169_1_280 → @Eq Real ec41470_7169_1_19 ec41470_7169_1_113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_254 ec41470_7169_1_280) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_519 p r ec41470_7169_1_113 ec41470_7169_1_19 ec41470_7169_1_254 ec41470_7169_1_280 (ec41470_7169_1_747 p r)

private theorem ec41470_7169_1_758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_336 ec41470_7169_1_356) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_669 p r (ec41470_7169_1_621 p r)

private theorem ec41470_7169_1_759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_142 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_64) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_64 (ec41470_7169_1_142 p) ec41470_7169_1_182 (ec41470_7169_1_756 p r)

private theorem ec41470_7169_1_760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (ec41470_7169_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_64) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_64 (ec41470_7169_1_142 p) ec41470_7169_1_182 (ec41470_7169_1_756 p r)

private theorem ec41470_7169_1_761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_64 ec41470_7169_1_182 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_64 (ec41470_7169_1_142 p) ec41470_7169_1_182 (ec41470_7169_1_756 p r)

private theorem ec41470_7169_1_762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) ec41470_7169_1_36 ec41470_7169_1_285 → @Eq Real ec41470_7169_1_18 ec41470_7169_1_36 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_249 ec41470_7169_1_285) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_517 p r ec41470_7169_1_18 ec41470_7169_1_36 ec41470_7169_1_249 ec41470_7169_1_285 (ec41470_7169_1_755 p r)

private theorem ec41470_7169_1_763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_7169_1_16) ec41470_7169_1_289 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_7169_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_7169_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_259 ec41470_7169_1_289) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_526 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_7169_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_7169_1_16) ec41470_7169_1_259 ec41470_7169_1_289 (ec41470_7169_1_752 p r)

private theorem ec41470_7169_1_764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_54 ec41470_7169_1_138 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_54 ec41470_7169_1_17 ec41470_7169_1_138 (ec41470_7169_1_761 p r)

private theorem ec41470_7169_1_765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) ec41470_7169_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_54 ec41470_7169_1_17 ec41470_7169_1_138 (ec41470_7169_1_761 p r)

private theorem ec41470_7169_1_766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7169_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_54 ec41470_7169_1_17 ec41470_7169_1_138 (ec41470_7169_1_761 p r)

private theorem ec41470_7169_1_767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_142 p))) ec41470_7169_1_242 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_525 p r (ec41470_7169_1_142 p) ec41470_7169_1_242 (ec41470_7169_1_760 p r)

private theorem ec41470_7169_1_768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (ec41470_7169_1_81 p) ec41470_7169_1_378 → @Eq Real (ec41470_7169_1_142 p) (ec41470_7169_1_81 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_243 ec41470_7169_1_378) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_517 p r (ec41470_7169_1_142 p) (ec41470_7169_1_81 p) ec41470_7169_1_243 ec41470_7169_1_378 (ec41470_7169_1_759 p r)

private theorem ec41470_7169_1_769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7169_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_26) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_26 ec41470_7169_1_20 ec41470_7169_1_109 (ec41470_7169_1_764 p r)

private theorem ec41470_7169_1_770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_26 ec41470_7169_1_109 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_26 ec41470_7169_1_20 ec41470_7169_1_109 (ec41470_7169_1_764 p r)

private theorem ec41470_7169_1_771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) ec41470_7169_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_26) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_26 ec41470_7169_1_20 ec41470_7169_1_109 (ec41470_7169_1_764 p r)

private theorem ec41470_7169_1_772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (ec41470_7169_1_153 p) ec41470_7169_1_325 → @Eq Real (ec41470_7169_1_153 p) (ec41470_7169_1_149 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_242 ec41470_7169_1_325) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_519 p r (ec41470_7169_1_149 p) (ec41470_7169_1_153 p) ec41470_7169_1_242 ec41470_7169_1_325 (ec41470_7169_1_767 p r)

private theorem ec41470_7169_1_773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_310 ec41470_7169_1_357) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_706 p r (ec41470_7169_1_610 p r)

private theorem ec41470_7169_1_774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) ec41470_7169_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 ec41470_7169_1_3) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r ec41470_7169_1_3 ec41470_7169_1_38 ec41470_7169_1_73 (ec41470_7169_1_770 p r)

private theorem ec41470_7169_1_775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7169_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 ec41470_7169_1_3) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r ec41470_7169_1_3 ec41470_7169_1_38 ec41470_7169_1_73 (ec41470_7169_1_770 p r)

private theorem ec41470_7169_1_776 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r) ec41470_7169_1_3 ec41470_7169_1_73 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_513 p r ec41470_7169_1_3 ec41470_7169_1_38 ec41470_7169_1_73 (ec41470_7169_1_770 p r)

private theorem ec41470_7169_1_777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_331 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_276 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_270 ec41470_7169_1_319) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_741 p r (ec41470_7169_1_554 p r)

private theorem ec41470_7169_1_778 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_270 ec41470_7169_1_319) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_777 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule_q842 (ec41470_7169_1_276 p))

private theorem ec41470_7169_1_779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7169_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7169_1_194 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_512 p r (nat_lit 1) ec41470_7169_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 205064241628)) (ec41470_7169_1_776 p r)

private theorem ec41470_7169_1_780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) ec41470_7169_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7169_1_194 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_514 p r (nat_lit 1) ec41470_7169_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 205064241628)) (ec41470_7169_1_776 p r)

private theorem ec41470_7169_1_781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_7169_1_38) (Nat.mul (nat_lit 1048576) ec41470_7169_1_216) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_518 p r ec41470_7169_1_38 ec41470_7169_1_216 (nat_lit 1048576) (ec41470_7169_1_774 p r)

private theorem ec41470_7169_1_782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_7169_1_38)) (Nat.mul (nat_lit 69) ec41470_7169_1_211) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_524 p r ec41470_7169_1_38 ec41470_7169_1_211 (nat_lit 69) (ec41470_7169_1_775 p r)

private theorem ec41470_7169_1_783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_342 ec41470_7169_1_335) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_661 p r (ec41470_7169_1_673 p r)

private theorem ec41470_7169_1_784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 99)) ec41470_7169_1_398) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_398 Bool.false (nat_lit 99) (ec41470_7169_1_778 p r)

private theorem ec41470_7169_1_785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7169_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add (nat_lit 0) ec41470_7169_1_216) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_521 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7169_1_38 (nat_lit 0) ec41470_7169_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_7169_1_516 p r)) (ec41470_7169_1_774 p r)

private theorem ec41470_7169_1_786 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add (nat_lit 0) ec41470_7169_1_216) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_785 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec41470_7169_1_787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) ec41470_7169_1_164 ec41470_7169_1_278 → @Eq Real ec41470_7169_1_164 ec41470_7169_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_208 ec41470_7169_1_278) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_519 p r ec41470_7169_1_14 ec41470_7169_1_164 ec41470_7169_1_208 ec41470_7169_1_278 (ec41470_7169_1_779 p r)

private theorem ec41470_7169_1_788 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_153 p) (ec41470_7169_1_149 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_242 ec41470_7169_1_325) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_772 p r (ec41470_7169_1_514 p r ec41470_7169_1_191 (ec41470_7169_1_153 p) (ec41470_7169_1_508 p r) (ec41470_7169_1_515 p r))

private theorem ec41470_7169_1_789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_242 ec41470_7169_1_325) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_788 p r (ec41470_7169_1_146 p)

private theorem ec41470_7169_1_790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) ec41470_7169_1_122 ec41470_7169_1_261 → @LT.lt Real Real.instLT ec41470_7169_1_57 ec41470_7169_1_122 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_228 ec41470_7169_1_261) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_521 p r ec41470_7169_1_57 ec41470_7169_1_122 ec41470_7169_1_228 ec41470_7169_1_261 (ec41470_7169_1_782 p r)

private theorem ec41470_7169_1_791 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_404 ec41470_7169_1_418) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_704 p r (ec41470_7169_1_637 p r)

private theorem ec41470_7169_1_792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_444 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_400 ec41470_7169_1_444) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_400 ec41470_7169_1_444 Bool.false Bool.false (ec41470_7169_1_784 p r)

private theorem ec41470_7169_1_793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 14593394106)) ec41470_7169_1_226) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_226 Bool.true (nat_lit 14593394106) (ec41470_7169_1_786 p r)

private theorem ec41470_7169_1_794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 3276799)) ec41470_7169_1_392) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_392 Bool.false (nat_lit 3276799) (ec41470_7169_1_789 p r)

private theorem ec41470_7169_1_795 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_300 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7169_1_181 p r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_274 ec41470_7169_1_296) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_714 p r (ec41470_7169_1_633 p r)

private theorem ec41470_7169_1_796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_274 ec41470_7169_1_296) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_795 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule_q842 (ec41470_7169_1_217 p r))

private theorem ec41470_7169_1_797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_7169_1_164 (ec41470_7169_1_47 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_277 ec41470_7169_1_292) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_705 p r (ec41470_7169_1_644 p r)

private theorem ec41470_7169_1_798 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_358 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_237 ec41470_7169_1_358) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_237 ec41470_7169_1_358 Bool.true Bool.true (ec41470_7169_1_793 p r)

private theorem ec41470_7169_1_799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_377 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_395 ec41470_7169_1_377) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_395 ec41470_7169_1_377 Bool.false Bool.false (ec41470_7169_1_794 p r)

private theorem ec41470_7169_1_800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_277 ec41470_7169_1_292) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_797 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec41470_7169_1_154 (ec41470_7169_1_30 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec41470_7169_1_509)

private theorem ec41470_7169_1_801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 99)) ec41470_7169_1_393) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_393 Bool.false (nat_lit 99) (ec41470_7169_1_796 p r)

private theorem ec41470_7169_1_802 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 638975999)) ec41470_7169_1_394) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_394 Bool.false (nat_lit 638975999) (ec41470_7169_1_800 p r)

private theorem ec41470_7169_1_803 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_314 p r) ec41470_7169_1_19) (Nat.add ec41470_7169_1_272 ec41470_7169_1_280) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_719 p r (ec41470_7169_1_685 p r)

private theorem ec41470_7169_1_804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 205064241628) ec41470_7169_1_194 (Nat.add (Nat.add ec41470_7169_1_533 ec41470_7169_1_535) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec41470_7169_1_267) ec41470_7169_1_295)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (Nat.add ec41470_7169_1_533 ec41470_7169_1_535) s → @LE.le Real Real.instLE (ec41470_7169_1_181 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec41470_7169_1_204 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_665 p r (ec41470_7169_1_737 p r)

private theorem ec41470_7169_1_805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 205064241628) ec41470_7169_1_194 (Nat.add (Nat.add ec41470_7169_1_533 ec41470_7169_1_535) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add (Nat.mul (nat_lit 2) ec41470_7169_1_267) ec41470_7169_1_295)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (Nat.add ec41470_7169_1_533 ec41470_7169_1_535) s → @LE.le Real Real.instLE (ec41470_7169_1_181 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec41470_7169_1_204 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_804 p r (nat_lit 49)

private theorem ec41470_7169_1_806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (Nat.add ec41470_7169_1_533 ec41470_7169_1_535) s → @LE.le Real Real.instLE (ec41470_7169_1_181 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec41470_7169_1_204 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_805 p r ((by decide +kernel))

private theorem ec41470_7169_1_807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 205064241628) ec41470_7169_1_194 (ec41470_7169_1_510 p r)) (Nat.add ec41470_7169_1_533 ec41470_7169_1_535) Bool.true → @LE.le Real Real.instLE (ec41470_7169_1_181 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec41470_7169_1_204 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_806 p r Bool.true

private theorem ec41470_7169_1_808 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_123 p) (ec41470_7169_1_66 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_294 ec41470_7169_1_263) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_666 p r (ec41470_7169_1_739 p r)

private theorem ec41470_7169_1_809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_294 ec41470_7169_1_263) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_808 p r (ec41470_7169_1_95 p)

private theorem ec41470_7169_1_810 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_47 p) ec41470_7169_1_18) (Nat.add ec41470_7169_1_292 ec41470_7169_1_248) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_655 p r (ec41470_7169_1_754 p r)

private theorem ec41470_7169_1_811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 3276799)) ec41470_7169_1_388) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_388 Bool.false (nat_lit 3276799) (ec41470_7169_1_809 p r)

private theorem ec41470_7169_1_812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_314 p r) (ec41470_7169_1_300 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_273 ec41470_7169_1_275) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_720 p r (ec41470_7169_1_707 p r)

private theorem ec41470_7169_1_813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_273 ec41470_7169_1_275) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_812 p r (ec41470_7169_1_309 p r).2

private theorem ec41470_7169_1_814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_327 ec41470_7169_1_386) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_688 p r (ec41470_7169_1_744 p r)

private theorem ec41470_7169_1_815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 99)) ec41470_7169_1_379) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_379 Bool.false (nat_lit 99) (ec41470_7169_1_813 p r)

private theorem ec41470_7169_1_816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) ec41470_7169_1_467 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_436 ec41470_7169_1_467) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_487 p r ec41470_7169_1_436 ec41470_7169_1_467 Bool.false Bool.false (ec41470_7169_1_814 p r)

private theorem ec41470_7169_1_817 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_7169_1_19 ec41470_7169_1_113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_254 ec41470_7169_1_280) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_757 p r (ec41470_7169_1_685 p r)

private theorem ec41470_7169_1_818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_254 ec41470_7169_1_280) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_817 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_7169_1_819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_181 p r) ec41470_7169_1_56) (Nat.add ec41470_7169_1_295 ec41470_7169_1_230) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_641 p r (ec41470_7169_1_781 p r)

private theorem ec41470_7169_1_820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_397 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_382 ec41470_7169_1_397) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_382 ec41470_7169_1_397 Bool.false Bool.false (ec41470_7169_1_815 p r)

private theorem ec41470_7169_1_821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_7169_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_7169_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_259 ec41470_7169_1_289) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_763 p r (ec41470_7169_1_682 p r)

private theorem ec41470_7169_1_822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_259 ec41470_7169_1_289) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_821 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec41470_7169_1_823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 6399590299)) ec41470_7169_1_374) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_374 Bool.false (nat_lit 6399590299) (ec41470_7169_1_818 p r)

private theorem ec41470_7169_1_824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 24959999)) ec41470_7169_1_380) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_380 Bool.false (nat_lit 24959999) (ec41470_7169_1_822 p r)

private theorem ec41470_7169_1_825 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_7169_1_18 ec41470_7169_1_36 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_249 ec41470_7169_1_285) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_762 p r (ec41470_7169_1_695 p r)

private theorem ec41470_7169_1_826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_249 ec41470_7169_1_285) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_825 p r ec41470_7169_1_58

private theorem ec41470_7169_1_827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_443 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_376 ec41470_7169_1_443) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_376 ec41470_7169_1_443 Bool.false Bool.false (ec41470_7169_1_823 p r)

private theorem ec41470_7169_1_828 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_7169_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_7169_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_290 ec41470_7169_1_233) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_690 p r (ec41470_7169_1_765 p r)

private theorem ec41470_7169_1_829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_290 ec41470_7169_1_233) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_828 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec41470_7169_1_830 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_410 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_385 ec41470_7169_1_410) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_385 ec41470_7169_1_410 Bool.false Bool.true (ec41470_7169_1_824 p r)

private theorem ec41470_7169_1_831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_276 p) (ec41470_7169_1_204 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_268 ec41470_7169_1_265) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_732 p r (ec41470_7169_1_731 p r)

private theorem ec41470_7169_1_832 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 3276799)) ec41470_7169_1_373) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_373 Bool.false (nat_lit 3276799) (ec41470_7169_1_826 p r)

private theorem ec41470_7169_1_833 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 638975999)) ec41470_7169_1_368) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_368 Bool.false (nat_lit 638975999) (ec41470_7169_1_829 p r)

private theorem ec41470_7169_1_834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_268 ec41470_7169_1_265) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_831 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec41470_7169_1_108 p) (ec41470_7169_1_157 p) (ec41470_7169_1_120 p) (ec41470_7169_1_276 p) (ec41470_7169_1_204 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec41470_7169_1_130 p (ec41470_7169_1_157 p)) (ec41470_7169_1_276 p) (ec41470_7169_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec41470_7169_1_108 p) (ec41470_7169_1_157 p) (ec41470_7169_1_144 p) (ec41470_7169_1_197 p) (ec41470_7169_1_279 p) (ec41470_7169_1_111 p) (ec41470_7169_1_159 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec41470_7169_1_157 p) (ec41470_7169_1_144 p) ec41470_7169_1_38 (ec41470_7169_1_144 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec41470_7169_1_144 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec41470_7169_1_157 p) (ec41470_7169_1_108 p) (ec41470_7169_1_197 p) (ec41470_7169_1_144 p) (ec41470_7169_1_279 p) (ec41470_7169_1_159 p) (ec41470_7169_1_111 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec41470_7169_1_157 p) ec41470_7169_1_38 (ec41470_7169_1_144 p) (ec41470_7169_1_144 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec41470_7169_1_144 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec41470_7169_1_204 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_7169_1_157 p) (ec41470_7169_1_120 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_7169_1_38 (ec41470_7169_1_120 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)))

private theorem ec41470_7169_1_835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_7169_1_39 ec41470_7169_1_17)) (Nat.add ec41470_7169_1_283 ec41470_7169_1_236) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_703 p r (ec41470_7169_1_766 p r)

private theorem ec41470_7169_1_836 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 99)) ec41470_7169_1_366) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_366 Bool.false (nat_lit 99) (ec41470_7169_1_834 p r)

private theorem ec41470_7169_1_837 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_396 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_375 ec41470_7169_1_396) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_375 ec41470_7169_1_396 Bool.false Bool.false (ec41470_7169_1_833 p r)

private theorem ec41470_7169_1_838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_7169_1_20 ec41470_7169_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_284 ec41470_7169_1_227) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_702 p r (ec41470_7169_1_771 p r)

private theorem ec41470_7169_1_839 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_284 ec41470_7169_1_227) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_838 p r ec41470_7169_1_59

private theorem ec41470_7169_1_840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) ec41470_7169_1_14 ec41470_7169_1_207 → @Eq Real ec41470_7169_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_7169_1_39 ec41470_7169_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_365 ec41470_7169_1_207) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_519 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_7169_1_39 ec41470_7169_1_17) ec41470_7169_1_14 ec41470_7169_1_365 ec41470_7169_1_207 (ec41470_7169_1_835 p r)

private theorem ec41470_7169_1_841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_433 ec41470_7169_1_427) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_727 p r (ec41470_7169_1_758 p r)

private theorem ec41470_7169_1_842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 3276799)) ec41470_7169_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_363 Bool.false (nat_lit 3276799) (ec41470_7169_1_839 p r)

private theorem ec41470_7169_1_843 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_446 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_369 ec41470_7169_1_446) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_369 ec41470_7169_1_446 Bool.false Bool.false (ec41470_7169_1_836 p r)

private theorem ec41470_7169_1_844 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_348 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_314 p r) ec41470_7169_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_312 ec41470_7169_1_383) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_619 p r (ec41470_7169_1_803 p r)

private theorem ec41470_7169_1_845 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_312 ec41470_7169_1_383) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_844 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_7169_1_347 p r) (ec41470_7169_1_308 p r) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_7169_1_106 (ec41470_7169_1_308 p r) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 (ec41470_7169_1_309 p r).1)

private theorem ec41470_7169_1_846 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_442 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_367 ec41470_7169_1_442) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_367 ec41470_7169_1_442 Bool.false Bool.false (ec41470_7169_1_842 p r)

private theorem ec41470_7169_1_847 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_7169_1_164 ec41470_7169_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_208 ec41470_7169_1_278) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_787 p r (ec41470_7169_1_697 p r)

private theorem ec41470_7169_1_848 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_208 ec41470_7169_1_278) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_847 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec41470_7169_1_154 Bool.false (nat_lit 10000000000) (nat_lit 1) ec41470_7169_1_133)

private theorem ec41470_7169_1_849 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 99)) ec41470_7169_1_431) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_431 Bool.false (nat_lit 99) (ec41470_7169_1_845 p r)

private theorem ec41470_7169_1_850 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 638975999)) ec41470_7169_1_360) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_360 Bool.false (nat_lit 638975999) (ec41470_7169_1_848 p r)

private theorem ec41470_7169_1_851 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_422 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_432 ec41470_7169_1_422) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_432 ec41470_7169_1_422 Bool.false Bool.false (ec41470_7169_1_849 p r)

private theorem ec41470_7169_1_852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_415 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_362 ec41470_7169_1_415) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_362 ec41470_7169_1_415 Bool.false Bool.false (ec41470_7169_1_850 p r)

private theorem ec41470_7169_1_853 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_123 p) ec41470_7169_1_20)) (Nat.add ec41470_7169_1_256 ec41470_7169_1_223) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_749 p r (ec41470_7169_1_769 p r)

private theorem ec41470_7169_1_854 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7169_1_516 p r) (ec41470_7169_1_202 p) ec41470_7169_1_291 → @Eq Real (ec41470_7169_1_202 p) (ec41470_7169_1_131 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_351 ec41470_7169_1_291) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_519 p r (ec41470_7169_1_131 p) (ec41470_7169_1_202 p) ec41470_7169_1_351 ec41470_7169_1_291 (ec41470_7169_1_853 p r)

private theorem ec41470_7169_1_855 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_391 ec41470_7169_1_452) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_743 p r (ec41470_7169_1_791 p r)

private theorem ec41470_7169_1_856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7169_1_188 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7169_1_181 p r) ec41470_7169_1_56) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_311 ec41470_7169_1_371) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_639 p r (ec41470_7169_1_819 p r)

private theorem ec41470_7169_1_857 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_426 ec41470_7169_1_424) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_751 p r (ec41470_7169_1_783 p r)

private theorem ec41470_7169_1_858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_413 ec41470_7169_1_390) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_684 p r (ec41470_7169_1_811 p r)

private theorem ec41470_7169_1_859 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_7169_1_57 ec41470_7169_1_122 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_228 ec41470_7169_1_261) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_790 p r (ec41470_7169_1_753 p r)

private theorem ec41470_7169_1_860 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_228 ec41470_7169_1_261) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_859 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_7169_1_861 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) ec41470_7169_1_492 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_455 ec41470_7169_1_492) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_487 p r ec41470_7169_1_455 ec41470_7169_1_492 Bool.false Bool.false (ec41470_7169_1_857 p r)

private theorem ec41470_7169_1_862 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 212258302)) ec41470_7169_1_353) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_353 Bool.true (nat_lit 212258302) (ec41470_7169_1_860 p r)

private theorem ec41470_7169_1_863 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_311 ec41470_7169_1_371) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_856 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_7169_1_181 p r)).2.1 ((ec41470_7169_1_172 p r).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7169_1_193 p) (ec41470_7169_1_9 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 2052) ec41470_7169_1_33 (ec41470_7169_1_287 p) ec41470_7169_1_140 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7169_1_193 p) (nat_lit 0) ec41470_7169_1_67 (ec41470_7169_1_307 p) (ec41470_7169_1_438 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec41470_7169_1_350 p Bool.false Bool.false (ec41470_7169_1_326 p Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_7169_1_302 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7169_1_117 p) (nat_lit 0) ec41470_7169_1_53 (ec41470_7169_1_306 p) (ec41470_7169_1_451 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_7169_1_30 p) ec41470_7169_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 98))).1)) (ec41470_7169_1_502 p))) (ec41470_7169_1_231 p r)) ((ec41470_7169_1_147 p).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 260) ec41470_7169_1_27 (ec41470_7169_1_187 p) ec41470_7169_1_148 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7169_1_137 p) (nat_lit 0) ec41470_7169_1_49 (ec41470_7169_1_221 p) (ec41470_7169_1_430 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec41470_7169_1_298 p Bool.false Bool.false (ec41470_7169_1_257 p Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_7169_1_213 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7169_1_30 p) (nat_lit 0) ec41470_7169_1_61 (ec41470_7169_1_220 p) (ec41470_7169_1_384 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.s p)).1)) (ec41470_7169_1_472 p))))))

private theorem ec41470_7169_1_864 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 49)) ec41470_7169_1_428) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_428 Bool.true (nat_lit 49) (ec41470_7169_1_863 p r)

private theorem ec41470_7169_1_865 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_441 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_429 ec41470_7169_1_441) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_429 ec41470_7169_1_441 Bool.true Bool.false (ec41470_7169_1_864 p r)

private theorem ec41470_7169_1_866 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_142 p) (ec41470_7169_1_81 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_243 ec41470_7169_1_378) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_768 p r (ec41470_7169_1_810 p r)

private theorem ec41470_7169_1_867 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_243 ec41470_7169_1_378) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_866 p r (ec41470_7169_1_530 p)

private theorem ec41470_7169_1_868 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7169_1_202 p) (ec41470_7169_1_131 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_351 ec41470_7169_1_291) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_854 p r (ec41470_7169_1_659 p r)

private theorem ec41470_7169_1_869 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 3276799)) ec41470_7169_1_420) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_420 Bool.false (nat_lit 3276799) (ec41470_7169_1_867 p r)

private theorem ec41470_7169_1_870 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_351 ec41470_7169_1_291) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_868 p r (ec41470_7169_1_532 p)

private theorem ec41470_7169_1_871 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 3276799)) ec41470_7169_1_419) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_419 Bool.false (nat_lit 3276799) (ec41470_7169_1_870 p r)

private theorem ec41470_7169_1_872 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_464 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_421 ec41470_7169_1_464) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_421 ec41470_7169_1_464 Bool.false Bool.true (ec41470_7169_1_871 p r)

private theorem ec41470_7169_1_873 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_382 ec41470_7169_1_397) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_820 p r (ec41470_7169_1_801 p r)

private theorem ec41470_7169_1_874 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_7169_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_7169_1_39 ec41470_7169_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_365 ec41470_7169_1_207) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_840 p r (ec41470_7169_1_780 p r)

private theorem ec41470_7169_1_875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_365 ec41470_7169_1_207) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_874 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec41470_7169_1_876 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.mul (Nat.succ (nat_lit 638975999)) ec41470_7169_1_414) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_520 p r ec41470_7169_1_414 Bool.false (nat_lit 638975999) (ec41470_7169_1_875 p r)

private theorem ec41470_7169_1_877 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_395 ec41470_7169_1_377) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_799 p r (ec41470_7169_1_832 p r)

private theorem ec41470_7169_1_878 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_407 ec41470_7169_1_448) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_726 p r (ec41470_7169_1_858 p r)

private theorem ec41470_7169_1_879 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_375 ec41470_7169_1_396) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_837 p r (ec41470_7169_1_802 p r)

private theorem ec41470_7169_1_880 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_429 ec41470_7169_1_441) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_865 p r (ec41470_7169_1_745 p r)

private theorem ec41470_7169_1_881 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_237 ec41470_7169_1_358) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_798 p r (ec41470_7169_1_862 p r)

private theorem ec41470_7169_1_882 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_436 ec41470_7169_1_467) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_816 p r (ec41470_7169_1_855 p r)

private theorem ec41470_7169_1_883 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_400 ec41470_7169_1_444) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_792 p r (ec41470_7169_1_873 p r)

private theorem ec41470_7169_1_884 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_457 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_462 ec41470_7169_1_457) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_462 ec41470_7169_1_457 Bool.false Bool.false (ec41470_7169_1_883 p r)

private theorem ec41470_7169_1_885 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_432 ec41470_7169_1_422) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_851 p r (ec41470_7169_1_869 p r)

private theorem ec41470_7169_1_886 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_376 ec41470_7169_1_443) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_827 p r (ec41470_7169_1_877 p r)

private theorem ec41470_7169_1_887 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_362 ec41470_7169_1_415) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_852 p r (ec41470_7169_1_876 p r)

private theorem ec41470_7169_1_888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_367 ec41470_7169_1_442) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_846 p r (ec41470_7169_1_879 p r)

private theorem ec41470_7169_1_889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_385 ec41470_7169_1_410) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_830 p r (ec41470_7169_1_881 p r)

private theorem ec41470_7169_1_890 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_465 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_447 ec41470_7169_1_465) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_447 ec41470_7169_1_465 Bool.true Bool.false (ec41470_7169_1_889 p r)

private theorem ec41470_7169_1_891 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add ec41470_7169_1_455 ec41470_7169_1_492) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_861 p r (ec41470_7169_1_882 p r)

private theorem ec41470_7169_1_892 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_421 ec41470_7169_1_464) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_872 p r (ec41470_7169_1_880 p r)

private theorem ec41470_7169_1_893 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_369 ec41470_7169_1_446) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_843 p r (ec41470_7169_1_887 p r)

private theorem ec41470_7169_1_894 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_456 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_460 ec41470_7169_1_456) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_460 ec41470_7169_1_456 Bool.false Bool.false (ec41470_7169_1_893 p r)

private theorem ec41470_7169_1_895 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_447 ec41470_7169_1_465) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_890 p r (ec41470_7169_1_878 p r)

private theorem ec41470_7169_1_896 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_500 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_496 ec41470_7169_1_500) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_496 ec41470_7169_1_500 Bool.true Bool.false (ec41470_7169_1_895 p r)

private theorem ec41470_7169_1_897 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_462 ec41470_7169_1_457) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_884 p r (ec41470_7169_1_886 p r)

private theorem ec41470_7169_1_898 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_460 ec41470_7169_1_456) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_894 p r (ec41470_7169_1_888 p r)

private theorem ec41470_7169_1_899 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_506 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_498 ec41470_7169_1_506) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_498 ec41470_7169_1_506 Bool.false Bool.true (ec41470_7169_1_898 p r)

private theorem ec41470_7169_1_900 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_496 ec41470_7169_1_500) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_896 p r (ec41470_7169_1_897 p r)

private theorem ec41470_7169_1_901 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) ec41470_7169_1_535 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add ec41470_7169_1_533 ec41470_7169_1_535) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r ec41470_7169_1_533 ec41470_7169_1_535 Bool.true Bool.true (ec41470_7169_1_900 p r)

private theorem ec41470_7169_1_902 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_516 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_522 p r

private theorem ec41470_7169_1_904 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7169_1_482 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7169_1_487 p r

private theorem ec41470_7169_1_905_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (@LE.le Real Real.instLE (ec41470_7169_1_347 p r) (ec41470_7169_1_332 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (@LE.le Real Real.instLE (ec41470_7169_1_347 p r) (ec41470_7169_1_332 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 84276) ec41470_7169_1_151 (ec41470_7169_1_475 p r) (Nat.add ec41470_7169_1_497 ec41470_7169_1_504) (ec41470_7169_1_904 p r ec41470_7169_1_497 ec41470_7169_1_504 Bool.true Bool.false (ec41470_7169_1_904 p r ec41470_7169_1_454 ec41470_7169_1_461 Bool.true Bool.false (ec41470_7169_1_904 p r ec41470_7169_1_423 ec41470_7169_1_425 Bool.true Bool.true (ec41470_7169_1_904 p r ec41470_7169_1_401 ec41470_7169_1_176 Bool.false Bool.true (ec41470_7169_1_491 p r ec41470_7169_1_399 Bool.false (nat_lit 49) (ec41470_7169_1_713 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec41470_7169_1_181 p r) (ec41470_7169_1_204 p) (ec41470_7169_1_542 p r) (ec41470_7169_1_807 p r (ec41470_7169_1_901 p r (ec41470_7169_1_899 p r (ec41470_7169_1_902 p r ec41470_7169_1_471 ec41470_7169_1_477 Bool.true Bool.true (ec41470_7169_1_902 p r ec41470_7169_1_411 ec41470_7169_1_458 Bool.true Bool.false (ec41470_7169_1_520 p r ec41470_7169_1_408 Bool.true (nat_lit 99) (ec41470_7169_1_691 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec41470_7169_1_332 p) (ec41470_7169_1_903 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec41470_7169_1_903 p r) (ec41470_7169_1_332 p) h) (ec41470_7169_1_334 p).1))) (ec41470_7169_1_885 p r)) (ec41470_7169_1_892 p r)))))))) (ec41470_7169_1_630 p r)) (ec41470_7169_1_773 p r)) (ec41470_7169_1_841 p r)) (ec41470_7169_1_891 p r)) ((by decide +kernel))

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7169_1_905_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7169_1_905_q842_oai
