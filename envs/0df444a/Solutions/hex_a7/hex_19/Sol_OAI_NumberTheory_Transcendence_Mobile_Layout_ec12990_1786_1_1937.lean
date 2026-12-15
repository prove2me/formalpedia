-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_1937
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:44:49.102945+00:00
-- url     : https://prove2.me/submissions/c52f2b8c-9eba-46d3-af28-be45c304b6d9

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.Complex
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
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_9b.hex_0b.Def_OAIQ840LP009
import Definitions.hex_d5.hex_7e.Def_OAIQ840LP012
import Theorems.hex_60.hex_8b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLe
import Theorems.hex_42.hex_fc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_2c.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_add
import Theorems.hex_70.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist
import Theorems.hex_95.hex_f0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join
import Theorems.hex_bc.hex_78.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left
import Theorems.hex_92.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge
import Theorems.hex_67.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right
import Theorems.hex_87.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_scale
import Theorems.hex_64.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single
import Theorems.hex_7c.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL
import Theorems.hex_d3.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR
import Theorems.hex_46.hex_87.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM
import Theorems.hex_92.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP
import Theorems.hex_4b.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM
import Theorems.hex_de.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP
import Theorems.hex_d5.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE
import Theorems.hex_c7.hex_a6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT
import Theorems.hex_7b.hex_0a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish
import Theorems.hex_a6.hex_ca.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full
import Theorems.hex_33.hex_46.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul
import Theorems.hex_8e.hex_43.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq
import Theorems.hex_4d.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev
import Theorems.hex_74.hex_30.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE
import Theorems.hex_f8.hex_41.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT
import Theorems.hex_d8.hex_70.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM
import Theorems.hex_a3.hex_d2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP
import Theorems.hex_b5.hex_dd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum
import Theorems.hex_43.hex_a9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail
import Theorems.hex_59.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM
import Theorems.hex_cc.hex_39.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP
import Theorems.hex_1f.hex_e4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Project_posLe
import Theorems.hex_4c.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe
import Theorems.hex_76.hex_22.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe
import Theorems.hex_05.hex_5e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe
import Theorems.hex_39.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken
import Theorems.hex_aa.hex_6f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2
import Theorems.hex_98.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose
import Theorems.hex_dd.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left
import Theorems.hex_72.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_a2.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear
import Theorems.hex_ce.hex_47.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule
import Theorems.hex_c8.hex_89.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq
import Theorems.hex_1b.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_10.hex_80.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_36.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_mul
import Theorems.hex_29.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_43.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven
import Theorems.hex_83.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules
import Theorems.hex_48.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_le
import Theorems.hex_f8.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_mul_rules
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7d.hex_26.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_e4.hex_c8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe
import Theorems.hex_d1.hex_c7.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_bScale
import Theorems.hex_f7.hex_f0.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_degree_lt_edge

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Good
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The good execution

At a good specialization the gate implements (possibly after changes
of basis, rank and small errors, and using a subset of the samples) a
well-conditioned demonstration, so is not down.

In the amplified variant the sample grid need not be well-conditioned
enough relative to the *ideal execution* precision. Instead we go
through the *localized* machine at much higher precision to clean the
labels and change the grid. Only then do we use the ideal execution,
at the new samples.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable {e : Layout} [Big e] {w : e.WorldData} {G : Strategy e.setup}

section Demo

private theorem ec12990_1337_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)

private theorem ec12990_1337_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_117 (ec12990_1337_1_278 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)

private theorem ec12990_1337_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)

private theorem ec12990_1337_1_284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2764912037716400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2764912037716400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2764912037716400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)

private theorem ec12990_1337_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_293 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_1337_1_281 e)

private theorem ec12990_1337_1_300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_115 (ec12990_1337_1_277 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_115 (ec12990_1337_1_105 e) (ec12990_1337_1_277 e) (ec12990_1337_1_282 e)

private theorem ec12990_1337_1_301 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_112 (ec12990_1337_1_276 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_112 (ec12990_1337_1_46 e) (ec12990_1337_1_276 e) (ec12990_1337_1_300 e)

private theorem ec12990_1337_1_303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_110 (ec12990_1337_1_274 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_110 (ec12990_1337_1_85 e) (ec12990_1337_1_274 e) (ec12990_1337_1_301 e)

private theorem ec12990_1337_1_304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_109 (ec12990_1337_1_273 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_109 (ec12990_1337_1_98 e) (ec12990_1337_1_273 e) (ec12990_1337_1_303 e)

private theorem ec12990_1337_1_307 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_107 (ec12990_1337_1_272 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_107 (ec12990_1337_1_41 e) (ec12990_1337_1_272 e) (ec12990_1337_1_304 e)

private theorem ec12990_1337_1_313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_104 (ec12990_1337_1_268 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_104 (ec12990_1337_1_114 e) (ec12990_1337_1_268 e) (ec12990_1337_1_307 e)

private theorem ec12990_1337_1_319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_101 (ec12990_1337_1_267 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_101 (ec12990_1337_1_21 e) (ec12990_1337_1_267 e) (ec12990_1337_1_313 e)

private theorem ec12990_1337_1_326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_97 (ec12990_1337_1_265 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_97 (ec12990_1337_1_86 e) (ec12990_1337_1_265 e) (ec12990_1337_1_319 e)

private theorem ec12990_1337_1_333 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_93 (ec12990_1337_1_262 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_93 (ec12990_1337_1_103 e) (ec12990_1337_1_262 e) (ec12990_1337_1_326 e)

private theorem ec12990_1337_1_336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1337_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1337_1_117 ec12990_1337_1_91) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_284 e ec12990_1337_1_91 ec12990_1337_1_11 (ec12990_1337_1_259 e) (ec12990_1337_1_333 e)

private theorem ec12990_1337_1_338 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_91 (ec12990_1337_1_259 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_91 ec12990_1337_1_11 (ec12990_1337_1_259 e) (ec12990_1337_1_333 e)

private theorem ec12990_1337_1_340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec12990_1337_1_11)) (Nat.mul (nat_lit 256) ec12990_1337_1_164) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_288 e ec12990_1337_1_11 ec12990_1337_1_164 (nat_lit 256) (ec12990_1337_1_336 e)

private theorem ec12990_1337_1_343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_87 (ec12990_1337_1_254 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_87 (ec12990_1337_1_79 e) (ec12990_1337_1_254 e) (ec12990_1337_1_338 e)

private theorem ec12990_1337_1_345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec12990_1337_1_73) ec12990_1337_1_139 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec12990_1337_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec12990_1337_1_73) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_168 ec12990_1337_1_139) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_293 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec12990_1337_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec12990_1337_1_73) ec12990_1337_1_168 ec12990_1337_1_139 (ec12990_1337_1_340 e)

private theorem ec12990_1337_1_348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_78 (ec12990_1337_1_253 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_78 ec12990_1337_1_12 (ec12990_1337_1_253 e) (ec12990_1337_1_343 e)

private theorem ec12990_1337_1_354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_72 (ec12990_1337_1_250 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_72 (ec12990_1337_1_89 e) (ec12990_1337_1_250 e) (ec12990_1337_1_348 e)

private theorem ec12990_1337_1_356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_68 (ec12990_1337_1_245 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_68 ec12990_1337_1_13 (ec12990_1337_1_245 e) (ec12990_1337_1_354 e)

private theorem ec12990_1337_1_363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_64 (ec12990_1337_1_240 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_64 ec12990_1337_1_67 (ec12990_1337_1_240 e) (ec12990_1337_1_356 e)

private theorem ec12990_1337_1_366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_60 (ec12990_1337_1_235 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_60 ec12990_1337_1_15 (ec12990_1337_1_235 e) (ec12990_1337_1_363 e)

private theorem ec12990_1337_1_371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_59 (ec12990_1337_1_222 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_59 ec12990_1337_1_75 (ec12990_1337_1_222 e) (ec12990_1337_1_366 e)

private theorem ec12990_1337_1_377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_53 (ec12990_1337_1_204 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_53 (ec12990_1337_1_52 e) (ec12990_1337_1_204 e) (ec12990_1337_1_371 e)

private theorem ec12990_1337_1_381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_47 (ec12990_1337_1_189 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_47 (ec12990_1337_1_84 e) (ec12990_1337_1_189 e) (ec12990_1337_1_377 e)

private theorem ec12990_1337_1_388 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e) ec12990_1337_1_36 ec12990_1337_1_132 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_280 e ec12990_1337_1_36 (ec12990_1337_1_108 e) ec12990_1337_1_132 (ec12990_1337_1_381 e)

private theorem ec12990_1337_1_393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2764912037716400) ec12990_1337_1_117 (ec12990_1337_1_278 e)) ec12990_1337_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1337_1_117 ec12990_1337_1_25) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_283 e ec12990_1337_1_25 ec12990_1337_1_73 ec12990_1337_1_81 (ec12990_1337_1_388 e)

private theorem ec12990_1337_1_399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1337_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec12990_1337_1_73) (Nat.mul (nat_lit 595) ec12990_1337_1_134) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_294 e ec12990_1337_1_73 ec12990_1337_1_134 (nat_lit 595) (ec12990_1337_1_393 e)

private theorem ec12990_1337_1_452 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec12990_1337_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec12990_1337_1_73) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_168 ec12990_1337_1_139) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_345 e (ec12990_1337_1_399 e)

private theorem ec12990_1337_1_453 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1337_1_281 e) (Nat.add ec12990_1337_1_168 ec12990_1337_1_139) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1337_1_452 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec12990_1786_1_21 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec12990_1786_1_31 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1786_1_21 e ec_h0).2

private theorem ec12990_1786_1_32 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1786_1_21 e ec_h0).1

private theorem ec12990_1786_1_33 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1786_1_31 e ec_h0).1

private theorem ec12990_1786_1_37 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1786_1_31 e ec_h0).2

private theorem ec12990_1786_1_38 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1786_1_37 e ec_h0).2

private theorem ec12990_1786_1_39 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1786_1_37 e ec_h0).1

private theorem ec12990_1786_1_40 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec12990_1786_1_5 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec12990_1786_1_5 e)).1

private theorem ec12990_1786_1_43 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec12990_1786_1_81 :
    @Eq Real ec12990_1786_1_65 ec12990_1786_1_65 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec12990_1786_1_65

private theorem ec12990_1786_1_111 :
    ∀ (y : Real), @LE.le Real Real.instLE ec12990_1786_1_65 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec12990_1786_1_65 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_1786_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec12990_1786_1_65

private theorem ec12990_1786_1_123 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec12990_1786_1_89) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_89 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec12990_1786_1_89

private theorem ec12990_1786_1_127 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec12990_1786_1_89) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_89 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec12990_1786_1_89

private theorem ec12990_1786_1_134 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec12990_1786_1_115 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec12990_1786_1_115 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec12990_1786_1_115

private theorem ec12990_1786_1_140 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec12990_1786_1_89) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec12990_1786_1_89

private theorem ec12990_1786_1_141 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec12990_1786_1_89) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_89 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_89 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec12990_1786_1_89 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_89 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec12990_1786_1_89

private theorem ec12990_1786_1_151 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec12990_1786_1_89), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 s ec12990_1786_1_89 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec12990_1786_1_89

private theorem ec12990_1786_1_189 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 20) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 20) (nat_lit 2) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel))

private theorem ec12990_1786_1_191 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec12990_1786_1_204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec12990_1786_1_71 e) ec12990_1786_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_71 e) ec12990_1786_1_65) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec12990_1786_1_71 e) ec12990_1786_1_65

private theorem ec12990_1786_1_228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_76 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1786_1_76 e) ec12990_1786_1_50)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1786_1_76 e) ec12990_1786_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_1786_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_76 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_76 e) → @LE.le Real Real.instLE (ec12990_1786_1_76 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1786_1_76 e) ec12990_1786_1_50) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec12990_1786_1_76 e) ec12990_1786_1_50 ((by decide +kernel))).2

private theorem ec12990_1786_1_229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_28 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 (ec12990_1786_1_28 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec12990_1786_1_39 e ec_h0)

private theorem ec12990_1786_1_230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_72 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1786_1_72 e) ec12990_1786_1_42)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1786_1_72 e) ec12990_1786_1_42)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_1786_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_72 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_72 e) → @LE.le Real Real.instLE (ec12990_1786_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1786_1_72 e) ec12990_1786_1_42) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec12990_1786_1_72 e) ec12990_1786_1_42 ((by decide +kernel))).2

private theorem ec12990_1786_1_231 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec12990_1786_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_28 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_111 (ec12990_1786_1_28 e) (ec12990_1786_1_39 e ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec12990_1786_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1786_1_76 e) ec12990_1786_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_1786_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_76 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_1786_1_228 e).2.1

private theorem ec12990_1786_1_243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_1786_1_72 e) ec12990_1786_1_42)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_1786_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_72 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_1786_1_230 e).2.1

private theorem ec12990_1786_1_258 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec12990_1786_1_251)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec12990_1786_1_251)) ec12990_1786_1_251) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec12990_1786_1_251

private theorem ec12990_1786_1_259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec12990_1786_1_255 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec12990_1786_1_255 e)

private theorem ec12990_1786_1_262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_255 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec12990_1786_1_255 e)

private theorem ec12990_1786_1_264 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec12990_1786_1_251) :=
  ec12990_1786_1_258.1

private theorem ec12990_1786_1_267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec12990_1786_1_235 e) (ec12990_1786_1_14 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec12990_1786_1_235 e)) (@Nat.cast Real Real.instNatCast (ec12990_1786_1_14 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec12990_1786_1_235 e) (ec12990_1786_1_14 e)

private theorem ec12990_1786_1_292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_1786_1_281 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec12990_1786_1_281 e))) (ec12990_1786_1_281 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec12990_1786_1_281 e)

private theorem ec12990_1786_1_294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec12990_1786_1_281 e))) (ec12990_1786_1_281 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_1786_1_292 e).2

private theorem ec12990_1786_1_295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_1786_1_281 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_1786_1_292 e).1

private theorem ec12990_1786_1_319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_275 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_28 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_275 e) → @LT.lt Real Real.instLT (ec12990_1786_1_28 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1786_1_275 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_28 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1786_1_275 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_1786_1_28 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_275 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_28 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_275 e) → @LE.le Real Real.instLE (ec12990_1786_1_28 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1786_1_275 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_28 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1786_1_275 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_1786_1_28 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_275 e) → @LE.le Real Real.instLE (ec12990_1786_1_275 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_28 e) → @LE.le Real Real.instLE (ec12990_1786_1_28 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_275 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_28 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_275 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_28 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)

private theorem ec12990_1786_1_329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_275 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_28 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_275 e) → @LE.le Real Real.instLE (ec12990_1786_1_28 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1786_1_275 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_28 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1786_1_275 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_1786_1_28 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_275 e) → @LE.le Real Real.instLE (ec12990_1786_1_275 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_28 e) → @LE.le Real Real.instLE (ec12990_1786_1_28 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_275 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_28 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_275 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_28 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_1786_1_319 e).2.2.2.2

private theorem ec12990_1786_1_343 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec12990_1786_1_254) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 3) ec12990_1786_1_65)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec12990_1786_1_254 ec12990_1786_1_65 Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3))

private theorem ec12990_1786_1_362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast (ec12990_1786_1_5 e)) (@Nat.cast Real Real.instNatCast (ec12990_1786_1_308 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt (ec12990_1786_1_5 e) (ec12990_1786_1_308 e) (@OAI.NumberTheory.Transcendence.Mobile.Layout.degree_lt_edge e ec_h0)).1

private theorem ec12990_1786_1_390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_281 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec12990_1786_1_281 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec12990_1786_1_72 e) ec12990_1786_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1

private theorem ec12990_1786_1_403 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370 ec12990_1786_1_55 ec12990_1786_1_370 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370

private theorem ec12990_1786_1_404 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_55 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370

private theorem ec12990_1786_1_405 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_55 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370

private theorem ec12990_1786_1_412 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377

private theorem ec12990_1786_1_413 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377 ec12990_1786_1_57 ec12990_1786_1_377 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377

private theorem ec12990_1786_1_414 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377

private theorem ec12990_1786_1_417 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_1786_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_1786_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec12990_1786_1_411

private theorem ec12990_1786_1_420 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_1786_1_411 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_1786_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec12990_1786_1_411

private theorem ec12990_1786_1_436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_53 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e)

private theorem ec12990_1786_1_439 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e) ec12990_1786_1_53 (ec12990_1786_1_401 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e)

private theorem ec12990_1786_1_451 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_53 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e)

private theorem ec12990_1786_1_452 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec12990_1786_1_323 e) ec12990_1786_1_254) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_323 e) ec12990_1786_1_254) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec12990_1786_1_323 e) ec12990_1786_1_254

private theorem ec12990_1786_1_490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_260 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_283 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec12990_1786_1_260 e) (ec12990_1786_1_283 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec12990_1786_1_56 (ec12990_1786_1_51 e))

private theorem ec12990_1786_1_492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_484 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_484 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec12990_1786_1_484 e)

private theorem ec12990_1786_1_494 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec12990_1786_1_484 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_484 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec12990_1786_1_484 e)

private theorem ec12990_1786_1_500 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_435 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_435 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_89 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_127 (ec12990_1786_1_435 e)

private theorem ec12990_1786_1_503 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_435 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_435 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_89 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_123 (ec12990_1786_1_435 e)

private theorem ec12990_1786_1_505 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_435 e) ec12990_1786_1_89 (ec12990_1786_1_435 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_151 (ec12990_1786_1_435 e)

private theorem ec12990_1786_1_508 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_435 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_435 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_140 (ec12990_1786_1_435 e)

private theorem ec12990_1786_1_514 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_510 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_1786_1_510 e)

private theorem ec12990_1786_1_515 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_510 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_510 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_510 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_1786_1_510 e)

private theorem ec12990_1786_1_526 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_293 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_76 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec12990_1786_1_293 e) (ec12990_1786_1_76 e) (ec12990_1786_1_33 e ec_h0) (ec12990_1786_1_295 e)

private theorem ec12990_1786_1_548 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_97 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e)

private theorem ec12990_1786_1_549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e) ec12990_1786_1_97 (ec12990_1786_1_480 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e)

private theorem ec12990_1786_1_552 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec12990_1786_1_323 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec12990_1786_1_28 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec12990_1786_1_323 e) (ec12990_1786_1_28 e) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec12990_1786_1_253 (ec12990_1786_1_28 e) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

private theorem ec12990_1786_1_553 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e)

private theorem ec12990_1786_1_556 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_97 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e)

private theorem ec12990_1786_1_557 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_86 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e)

private theorem ec12990_1786_1_558 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_86 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e)

private theorem ec12990_1786_1_561 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e) ec12990_1786_1_86 (ec12990_1786_1_495 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e)

private theorem ec12990_1786_1_566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e)

private theorem ec12990_1786_1_573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_570 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_570 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_1786_1_570 e)

private theorem ec12990_1786_1_582 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_108 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_114 (ec12990_1786_1_108 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec12990_1786_1_114 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec12990_1786_1_114 ec12990_1786_1_65 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec12990_1786_1_54))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec12990_1786_1_54 (ec12990_1786_1_51 e) (ec12990_1786_1_38 e ec_h0).1).1

private theorem ec12990_1786_1_588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_583 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec12990_1786_1_583 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec12990_1786_1_583 e)

private theorem ec12990_1786_1_622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_255 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_484 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_255 e) → @LT.lt Real Real.instLT (ec12990_1786_1_484 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1786_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_484 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_1786_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_1786_1_484 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_255 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_484 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_255 e) → @LE.le Real Real.instLE (ec12990_1786_1_484 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1786_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_484 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_1786_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_1786_1_484 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_255 e) → @LE.le Real Real.instLE (ec12990_1786_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_1786_1_484 e) → @LE.le Real Real.instLE (ec12990_1786_1_484 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_484 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_484 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec12990_1786_1_255 e) (ec12990_1786_1_484 e)

private theorem ec12990_1786_1_629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_330 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_71 e) (ec12990_1786_1_330 e) (ec12990_1786_1_40 e) (ec12990_1786_1_362 e ec_h0)

private theorem ec12990_1786_1_631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec12990_1786_1_49 (ec12990_1786_1_600 e) ec12990_1786_1_49 (ec12990_1786_1_600 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24) ec12990_1786_1_49 (ec12990_1786_1_600 e)

private theorem ec12990_1786_1_632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec12990_1786_1_49 (ec12990_1786_1_600 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec12990_1786_1_49 (ec12990_1786_1_600 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_49 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24) ec12990_1786_1_49 (ec12990_1786_1_600 e)

private theorem ec12990_1786_1_633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec12990_1786_1_49 (ec12990_1786_1_600 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec12990_1786_1_49 (ec12990_1786_1_600 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_49 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24) ec12990_1786_1_49 (ec12990_1786_1_600 e)

private theorem ec12990_1786_1_669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_330 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_359 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec12990_1786_1_330 e) (ec12990_1786_1_359 e) (ec12990_1786_1_267 e)

private theorem ec12990_1786_1_711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e) ec12990_1786_1_143 (ec12990_1786_1_670 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e)

private theorem ec12990_1786_1_712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e)

private theorem ec12990_1786_1_714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_143 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e)

private theorem ec12990_1786_1_717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_143 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e)

private theorem ec12990_1786_1_718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_108 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_72 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec12990_1786_1_108 e) (ec12990_1786_1_72 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec12990_1786_1_51 e) (ec12990_1786_1_25 e) (ec12990_1786_1_38 e ec_h0).2) (ec12990_1786_1_582 e ec_h0)

private theorem ec12990_1786_1_719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_715 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_715 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_1786_1_715 e)

private theorem ec12990_1786_1_720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_715 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_715 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_1786_1_715 e)

private theorem ec12990_1786_1_721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_715 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_715 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_1786_1_715 e)

private theorem ec12990_1786_1_723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_715 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_715 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_715 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_1786_1_715 e)

private theorem ec12990_1786_1_724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_715 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_715 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_715 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_1786_1_715 e)

private theorem ec12990_1786_1_725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_715 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_715 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_715 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_1786_1_715 e)

private theorem ec12990_1786_1_761 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370 ec12990_1786_1_18 ec12990_1786_1_177 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370 ec12990_1786_1_18 ec12990_1786_1_254 ec12990_1786_1_177 ec12990_1786_1_403

private theorem ec12990_1786_1_770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1786_1_319 e).1 ((ec12990_1786_1_228 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_293 e) (ec12990_1786_1_76 e) (ec12990_1786_1_295 e) (ec12990_1786_1_33 e ec_h0))) (ec12990_1786_1_229 e ec_h0)

private theorem ec12990_1786_1_773 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377 ec12990_1786_1_29 ec12990_1786_1_176 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377 ec12990_1786_1_29 ec12990_1786_1_270 ec12990_1786_1_176 ec12990_1786_1_413

private theorem ec12990_1786_1_779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_766 e) ec12990_1786_1_89 (ec12990_1786_1_766 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_151 (ec12990_1786_1_766 e)

private theorem ec12990_1786_1_781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_766 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_140 (ec12990_1786_1_766 e)

private theorem ec12990_1786_1_783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_766 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_89 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_127 (ec12990_1786_1_766 e)

private theorem ec12990_1786_1_784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_766 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_89 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_123 (ec12990_1786_1_766 e)

private theorem ec12990_1786_1_785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_780 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_780 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_780 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_1786_1_780 e)

private theorem ec12990_1786_1_787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_780 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_1786_1_780 e)

private theorem ec12990_1786_1_792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_283 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_108 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 20) (nat_lit 1))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec12990_1786_1_283 e) (ec12990_1786_1_108 e) Bool.false (nat_lit 20) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec12990_1786_1_107 (ec12990_1786_1_108 e) Bool.false (nat_lit 20) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec12990_1786_1_56)) ((by decide +kernel))).1 (ec12990_1786_1_582 e ec_h0)

private theorem ec12990_1786_1_808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e) ec12990_1786_1_13 (ec12990_1786_1_360 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e) ec12990_1786_1_13 (ec12990_1786_1_28 e) (ec12990_1786_1_360 e) (ec12990_1786_1_439 e)

private theorem ec12990_1786_1_819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e)

private theorem ec12990_1786_1_821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e)

private theorem ec12990_1786_1_822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e)

private theorem ec12990_1786_1_823 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e) ec12990_1786_1_124 (ec12990_1786_1_799 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e)

private theorem ec12990_1786_1_825 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_820 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_820 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_820 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_1786_1_820 e)

private theorem ec12990_1786_1_826 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_820 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_820 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_820 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_1786_1_820 e)

private theorem ec12990_1786_1_844 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_275 e) (ec12990_1786_1_28 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_275 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_28 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1786_1_329 e).2.2.2.2.2.2.1 (ec12990_1786_1_770 e ec_h0)

private theorem ec12990_1786_1_851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_435 e) ec12990_1786_1_53 (ec12990_1786_1_375 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_508 e ec12990_1786_1_53 (ec12990_1786_1_71 e) (ec12990_1786_1_375 e) (ec12990_1786_1_505 e)

private theorem ec12990_1786_1_860 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_820 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_65) ec12990_1786_1_184 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_820 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec12990_1786_1_65)) (Nat.mul n ec12990_1786_1_184) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_1786_1_820 e) ec12990_1786_1_65 ec12990_1786_1_184

private theorem ec12990_1786_1_888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e) ec12990_1786_1_41 (ec12990_1786_1_422 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_553 e ec12990_1786_1_41 (ec12990_1786_1_28 e) (ec12990_1786_1_422 e) (ec12990_1786_1_549 e)

private theorem ec12990_1786_1_892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e) ec12990_1786_1_45 (ec12990_1786_1_391 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_566 e ec12990_1786_1_45 (ec12990_1786_1_122 e) (ec12990_1786_1_391 e) (ec12990_1786_1_561 e)

private theorem ec12990_1786_1_932 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec12990_1786_1_49 (ec12990_1786_1_600 e) ec12990_1786_1_9 ec12990_1786_1_170 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24) ec12990_1786_1_49 (ec12990_1786_1_600 e) ec12990_1786_1_9 (ec12990_1786_1_484 e) ec12990_1786_1_170 (ec12990_1786_1_631 e)

private theorem ec12990_1786_1_941 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_435 e) ec12990_1786_1_13 ec12990_1786_1_185 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_508 e ec12990_1786_1_13 (ec12990_1786_1_255 e) ec12990_1786_1_185 (ec12990_1786_1_851 e)

private theorem ec12990_1786_1_955 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_260 e) (ec12990_1786_1_76 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_260 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_76 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec12990_1786_1_260 e) (ec12990_1786_1_76 e)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_330 e) (ec12990_1786_1_359 e) (ec12990_1786_1_629 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec12990_1786_1_330 e) (ec12990_1786_1_359 e) (ec12990_1786_1_267 e)))

private theorem ec12990_1786_1_963 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e) ec12990_1786_1_87 (ec12990_1786_1_489 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_712 e ec12990_1786_1_87 ec12990_1786_1_270 (ec12990_1786_1_489 e) (ec12990_1786_1_711 e)

private theorem ec12990_1786_1_966 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e) ec12990_1786_1_26 ec12990_1786_1_171 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_553 e ec12990_1786_1_26 (ec12990_1786_1_323 e) ec12990_1786_1_171 (ec12990_1786_1_888 e)

private theorem ec12990_1786_1_967 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e) ec12990_1786_1_20 (ec12990_1786_1_333 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_566 e ec12990_1786_1_20 ec12990_1786_1_65 (ec12990_1786_1_333 e) (ec12990_1786_1_892 e)

private theorem ec12990_1786_1_976 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec12990_1786_1_49 (ec12990_1786_1_600 e)) ec12990_1786_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_49 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_632 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec12990_1786_1_932 e)

private theorem ec12990_1786_1_978 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_71 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_330 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec12990_1786_1_71 e) (ec12990_1786_1_330 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec12990_1786_1_71 e) (ec12990_1786_1_330 e) (ec12990_1786_1_362 e ec_h0)) (ec12990_1786_1_40 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_113 (ec12990_1786_1_348 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec12990_1786_1_113 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)) (ec12990_1786_1_111 (ec12990_1786_1_330 e) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec12990_1786_1_308 e)).2 (ec12990_1786_1_629 e ec_h0)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec12990_1786_1_999 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_766 e) ec12990_1786_1_53 (ec12990_1786_1_701 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_781 e ec12990_1786_1_53 ec12990_1786_1_254 (ec12990_1786_1_701 e) (ec12990_1786_1_779 e)

private theorem ec12990_1786_1_1005 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e) ec12990_1786_1_80 (ec12990_1786_1_743 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_822 e ec12990_1786_1_80 ec12990_1786_1_254 (ec12990_1786_1_743 e) (ec12990_1786_1_823 e)

private theorem ec12990_1786_1_1009 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e) ec12990_1786_1_48 (ec12990_1786_1_397 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_712 e ec12990_1786_1_48 ec12990_1786_1_113 (ec12990_1786_1_397 e) (ec12990_1786_1_963 e)

private theorem ec12990_1786_1_1036 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e)) ec12990_1786_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_143 ec12990_1786_1_30) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_717 e ec12990_1786_1_30 ec12990_1786_1_65 (ec12990_1786_1_332 e) (ec12990_1786_1_1009 e)

private theorem ec12990_1786_1_1037 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e) ec12990_1786_1_30 (ec12990_1786_1_332 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_712 e ec12990_1786_1_30 ec12990_1786_1_65 (ec12990_1786_1_332 e) (ec12990_1786_1_1009 e)

private theorem ec12990_1786_1_1042 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec12990_1786_1_89 (ec12990_1786_1_766 e) ec12990_1786_1_13 (ec12990_1786_1_525 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_781 e ec12990_1786_1_13 (ec12990_1786_1_323 e) (ec12990_1786_1_525 e) (ec12990_1786_1_999 e)

private theorem ec12990_1786_1_1043 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_314 (ec12990_1786_1_1038 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)

private theorem ec12990_1786_1_1044 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894855680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894855680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)

private theorem ec12990_1786_1_1047 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894855680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894855680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_314 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)

private theorem ec12990_1786_1_1048 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894855680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894855680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894855680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_314 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)

private theorem ec12990_1786_1_1049 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_1786_1_1045 e)

private theorem ec12990_1786_1_1050 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_1786_1_1045 e)

private theorem ec12990_1786_1_1051 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_1786_1_1045 e)

private theorem ec12990_1786_1_1052 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_1786_1_1045 e)

private theorem ec12990_1786_1_1053 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_1786_1_1045 e)

private theorem ec12990_1786_1_1054 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec12990_1786_1_1045 e)

private theorem ec12990_1786_1_1055 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_1786_1_1045 e)

private theorem ec12990_1786_1_1056 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_1786_1_1045 e)

private theorem ec12990_1786_1_1059 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) ec12990_1786_1_65 ec12990_1786_1_322 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec12990_1786_1_65) (Nat.mul n ec12990_1786_1_322) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1056 e ec12990_1786_1_65 ec12990_1786_1_322

private theorem ec12990_1786_1_1065 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e) ec12990_1786_1_63 (ec12990_1786_1_602 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_822 e ec12990_1786_1_63 (ec12990_1786_1_323 e) (ec12990_1786_1_602 e) (ec12990_1786_1_1005 e)

private theorem ec12990_1786_1_1080 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e) ec12990_1786_1_0 ec12990_1786_1_180 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_822 e ec12990_1786_1_0 (ec12990_1786_1_484 e) ec12990_1786_1_180 (ec12990_1786_1_1065 e)

private theorem ec12990_1786_1_1091 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_124 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_819 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec12990_1786_1_1080 e)

private theorem ec12990_1786_1_1103 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)

private theorem ec12990_1786_1_1105 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_430 (ec12990_1786_1_1101 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)

private theorem ec12990_1786_1_1106 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)

private theorem ec12990_1786_1_1107 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348857124679680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348857124679680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348857124679680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)

private theorem ec12990_1786_1_1108 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_1786_1_1104 e)

private theorem ec12990_1786_1_1109 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_1786_1_1104 e)

private theorem ec12990_1786_1_1110 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec12990_1786_1_1104 e)

private theorem ec12990_1786_1_1111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_1786_1_1104 e)

private theorem ec12990_1786_1_1112 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_1786_1_1104 e)

private theorem ec12990_1786_1_1113 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_1786_1_1104 e)

private theorem ec12990_1786_1_1114 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_1786_1_1104 e)

private theorem ec12990_1786_1_1115 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_1786_1_1104 e)

private theorem ec12990_1786_1_1116 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec12990_1786_1_1104 e)

private theorem ec12990_1786_1_1117 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (ec12990_1786_1_155 e) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_155 e) y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1116 e (ec12990_1786_1_155 e)

private theorem ec12990_1786_1_1119 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_419 (ec12990_1786_1_1102 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)

private theorem ec12990_1786_1_1120 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)

private theorem ec12990_1786_1_1121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)

private theorem ec12990_1786_1_1122 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032710798190703894930080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032710798190703894930080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032710798190703894930080) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)

private theorem ec12990_1786_1_1124 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_1786_1_1123 e)

private theorem ec12990_1786_1_1125 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_1786_1_1123 e)

private theorem ec12990_1786_1_1126 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_1786_1_1123 e)

private theorem ec12990_1786_1_1127 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec12990_1786_1_1123 e)

private theorem ec12990_1786_1_1128 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_1786_1_1123 e)

private theorem ec12990_1786_1_1129 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_1786_1_1123 e)

private theorem ec12990_1786_1_1130 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec12990_1786_1_1123 e)

private theorem ec12990_1786_1_1131 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_1786_1_1123 e)

private theorem ec12990_1786_1_1132 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_1786_1_1123 e)

private theorem ec12990_1786_1_1133 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_1786_1_1123 e)

private theorem ec12990_1786_1_1134 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) ec12990_1786_1_65 ec12990_1786_1_440 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec12990_1786_1_65) (Nat.mul n ec12990_1786_1_440) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1112 e ec12990_1786_1_65 ec12990_1786_1_440

private theorem ec12990_1786_1_1136 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) ec12990_1786_1_270 ec12990_1786_1_486 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec12990_1786_1_270) (Nat.mul n ec12990_1786_1_486) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1112 e ec12990_1786_1_270 ec12990_1786_1_486

private theorem ec12990_1786_1_1137 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) ec12990_1786_1_65 ec12990_1786_1_432 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec12990_1786_1_65) (Nat.mul n ec12990_1786_1_432) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1128 e ec12990_1786_1_65 ec12990_1786_1_432

private theorem ec12990_1786_1_1147 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)

private theorem ec12990_1786_1_1148 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)

private theorem ec12990_1786_1_1149 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_507 (ec12990_1786_1_1145 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)

private theorem ec12990_1786_1_1151 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348856993627680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348856993627680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348856993627680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)

private theorem ec12990_1786_1_1152 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_1786_1_1150 e)

private theorem ec12990_1786_1_1153 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_1786_1_1150 e)

private theorem ec12990_1786_1_1154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_1786_1_1150 e)

private theorem ec12990_1786_1_1155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_1786_1_1150 e)

private theorem ec12990_1786_1_1156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec12990_1786_1_1150 e)

private theorem ec12990_1786_1_1157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_1786_1_1150 e)

private theorem ec12990_1786_1_1158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_1786_1_1150 e)

private theorem ec12990_1786_1_1159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec12990_1786_1_1150 e)

private theorem ec12990_1786_1_1160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_1786_1_1150 e)

private theorem ec12990_1786_1_1161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_1786_1_1150 e)

private theorem ec12990_1786_1_1162 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_155 e) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_155 e) y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1159 e (ec12990_1786_1_155 e)

private theorem ec12990_1786_1_1163 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) ec12990_1786_1_65 ec12990_1786_1_523 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec12990_1786_1_65) (Nat.mul n ec12990_1786_1_523) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1158 e ec12990_1786_1_65 ec12990_1786_1_523

private theorem ec12990_1786_1_1164 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) ec12990_1786_1_270 ec12990_1786_1_545 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec12990_1786_1_270) (Nat.mul n ec12990_1786_1_545) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1158 e ec12990_1786_1_270 ec12990_1786_1_545

private theorem ec12990_1786_1_1165 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_299 (ec12990_1786_1_1031 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_299 (ec12990_1786_1_112 e) (ec12990_1786_1_1031 e) (ec12990_1786_1_1043 e)

private theorem ec12990_1786_1_1168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_255 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_141 (ec12990_1786_1_435 e) (ec12990_1786_1_227 ec12990_1786_1_427) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_255 e) (nat_lit 0) ec12990_1786_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec12990_1786_1_510 e)) (ec12990_1786_1_500 e ec12990_1786_1_13 (ec12990_1786_1_255 e) ec12990_1786_1_185 (ec12990_1786_1_851 e)) (nat_lit 0) ((by decide +kernel)) (ec12990_1786_1_515 e ec12990_1786_1_221 ec12990_1786_1_427 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_1786_1_510 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_71 e) (nat_lit 0) ec12990_1786_1_209 (ec12990_1786_1_514 e) (ec12990_1786_1_503 e ec12990_1786_1_53 (ec12990_1786_1_71 e) (ec12990_1786_1_375 e) (ec12990_1786_1_505 e)) (ec12990_1786_1_40 e)) (ec12990_1786_1_515 e ec12990_1786_1_182 ec12990_1786_1_372 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_1786_1_510 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 (nat_lit 0) ec12990_1786_1_149 (ec12990_1786_1_514 e) (ec12990_1786_1_503 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec12990_1786_1_941 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_1786_1_510 e) (ec12990_1786_1_206 e) (ec12990_1786_1_255 e) ec12990_1786_1_276 ec12990_1786_1_166 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec12990_1786_1_510 e) (ec12990_1786_1_71 e) ec12990_1786_1_65 ec12990_1786_1_196 ec12990_1786_1_126 (ec12990_1786_1_500 e ec12990_1786_1_53 (ec12990_1786_1_71 e) (ec12990_1786_1_375 e) (ec12990_1786_1_505 e)) (ec12990_1786_1_500 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec12990_1786_1_941 e))) (ec12990_1786_1_503 e ec12990_1786_1_13 (ec12990_1786_1_255 e) ec12990_1786_1_185 (ec12990_1786_1_851 e)) (ec12990_1786_1_204 e))))

private theorem ec12990_1786_1_1170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_290 (ec12990_1786_1_1007 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_290 (ec12990_1786_1_653 e) (ec12990_1786_1_1007 e) (ec12990_1786_1_1165 e)

private theorem ec12990_1786_1_1172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (ec12990_1786_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 ec12990_1786_1_418) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e ec12990_1786_1_418 (ec12990_1786_1_112 e) (ec12990_1786_1_1098 e) (ec12990_1786_1_1105 e)

private theorem ec12990_1786_1_1173 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_418 (ec12990_1786_1_1098 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_418 (ec12990_1786_1_112 e) (ec12990_1786_1_1098 e) (ec12990_1786_1_1105 e)

private theorem ec12990_1786_1_1174 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_408 (ec12990_1786_1_1099 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_408 (ec12990_1786_1_112 e) (ec12990_1786_1_1099 e) (ec12990_1786_1_1119 e)

private theorem ec12990_1786_1_1175 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_268 (ec12990_1786_1_1001 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_268 (ec12990_1786_1_155 e) (ec12990_1786_1_1001 e) (ec12990_1786_1_1170 e)

private theorem ec12990_1786_1_1176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_487 (ec12990_1786_1_1140 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_487 (ec12990_1786_1_348 e) (ec12990_1786_1_1140 e) (ec12990_1786_1_1149 e)

private theorem ec12990_1786_1_1177 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_245 (ec12990_1786_1_959 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_245 (ec12990_1786_1_722 e) (ec12990_1786_1_959 e) (ec12990_1786_1_1175 e)

private theorem ec12990_1786_1_1178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_232 (ec12990_1786_1_942 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_232 (ec12990_1786_1_47 e) (ec12990_1786_1_942 e) (ec12990_1786_1_1177 e)

private theorem ec12990_1786_1_1179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_407 (ec12990_1786_1_1096 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_407 (ec12990_1786_1_273 e) (ec12990_1786_1_1096 e) (ec12990_1786_1_1173 e)

private theorem ec12990_1786_1_1180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_400 (ec12990_1786_1_1093 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_400 (ec12990_1786_1_653 e) (ec12990_1786_1_1093 e) (ec12990_1786_1_1174 e)

private theorem ec12990_1786_1_1181 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_217 (ec12990_1786_1_917 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_217 (ec12990_1786_1_297 e) (ec12990_1786_1_917 e) (ec12990_1786_1_1178 e)

private theorem ec12990_1786_1_1182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_195 (ec12990_1786_1_849 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_195 (ec12990_1786_1_364 e) (ec12990_1786_1_849 e) (ec12990_1786_1_1181 e)

private theorem ec12990_1786_1_1183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_484 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_141 (ec12990_1786_1_766 e) (Nat.add ec12990_1786_1_207 ec12990_1786_1_455) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_484 e) (nat_lit 0) ec12990_1786_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec12990_1786_1_780 e)) (ec12990_1786_1_783 e (nat_lit 1) (ec12990_1786_1_484 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec12990_1786_1_1042 e)) (nat_lit 0) ((by decide +kernel)) (ec12990_1786_1_785 e ec12990_1786_1_207 ec12990_1786_1_455 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_1786_1_780 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_323 e) (nat_lit 0) ec12990_1786_1_166 (ec12990_1786_1_787 e) (ec12990_1786_1_784 e ec12990_1786_1_13 (ec12990_1786_1_323 e) (ec12990_1786_1_525 e) (ec12990_1786_1_999 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec12990_1786_1_53 (ec12990_1786_1_401 e) (Nat.add ec12990_1786_1_211 ec12990_1786_1_257) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_323 e) (nat_lit 0) (ec12990_1786_1_68 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec12990_1786_1_447 e)) (ec12990_1786_1_451 e (nat_lit 1) (ec12990_1786_1_323 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec12990_1786_1_808 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_1786_1_447 e) ec12990_1786_1_211 ec12990_1786_1_257 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_1786_1_447 e) ec12990_1786_1_168 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_1786_1_447 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_28 e) (nat_lit 0) ec12990_1786_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_1786_1_447 e)) (ec12990_1786_1_436 e ec12990_1786_1_13 (ec12990_1786_1_28 e) (ec12990_1786_1_360 e) (ec12990_1786_1_439 e)) (ec12990_1786_1_229 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_1786_1_447 e) (ec12990_1786_1_60 e) (ec12990_1786_1_323 e) ec12990_1786_1_159 ec12990_1786_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_1786_1_447 e) (ec12990_1786_1_28 e) ec12990_1786_1_144 (nat_lit 2) (ec12990_1786_1_451 e ec12990_1786_1_13 (ec12990_1786_1_28 e) (ec12990_1786_1_360 e) (ec12990_1786_1_439 e))) (ec12990_1786_1_436 e (nat_lit 1) (ec12990_1786_1_323 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec12990_1786_1_808 e)) (ec12990_1786_1_552 e))))) (ec12990_1786_1_785 e ec12990_1786_1_221 ec12990_1786_1_368 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_1786_1_780 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_254 (nat_lit 0) ec12990_1786_1_209 (ec12990_1786_1_787 e) (ec12990_1786_1_784 e ec12990_1786_1_53 ec12990_1786_1_254 (ec12990_1786_1_701 e) (ec12990_1786_1_779 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_254 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec12990_1786_1_55 ec12990_1786_1_370 (Nat.add ec12990_1786_1_188 ec12990_1786_1_250) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_254 (nat_lit 0) (ec12990_1786_1_70 ec12990_1786_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec12990_1786_1_402) (ec12990_1786_1_405 ec12990_1786_1_18 ec12990_1786_1_254 ec12990_1786_1_177 ec12990_1786_1_403) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec12990_1786_1_402 ec12990_1786_1_188 ec12990_1786_1_250 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec12990_1786_1_402 ec12990_1786_1_133 Bool.true (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec12990_1786_1_402 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 (nat_lit 0) ec12990_1786_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec12990_1786_1_402) (ec12990_1786_1_404 (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) ec12990_1786_1_761) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec12990_1786_1_402 ec12990_1786_1_109 ec12990_1786_1_254 ec12990_1786_1_131 ec12990_1786_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec12990_1786_1_402 ec12990_1786_1_65 ec12990_1786_1_99 (nat_lit 3) (ec12990_1786_1_405 (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) ec12990_1786_1_761)) (ec12990_1786_1_404 ec12990_1786_1_18 ec12990_1786_1_254 ec12990_1786_1_177 ec12990_1786_1_403) ec12990_1786_1_343))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_1786_1_780 e) (ec12990_1786_1_453 e) (ec12990_1786_1_484 e) ec12990_1786_1_304 ec12990_1786_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec12990_1786_1_780 e) (ec12990_1786_1_323 e) ec12990_1786_1_254 ec12990_1786_1_160 ec12990_1786_1_196 (ec12990_1786_1_783 e ec12990_1786_1_13 (ec12990_1786_1_323 e) (ec12990_1786_1_525 e) (ec12990_1786_1_999 e)) (ec12990_1786_1_783 e ec12990_1786_1_53 ec12990_1786_1_254 (ec12990_1786_1_701 e) (ec12990_1786_1_779 e))) (ec12990_1786_1_784 e (nat_lit 1) (ec12990_1786_1_484 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec12990_1786_1_1042 e)) (ec12990_1786_1_452 e))))

private theorem ec12990_1786_1_1184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_475 (ec12990_1786_1_1139 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_475 ec12990_1786_1_35 (ec12990_1786_1_1139 e) (ec12990_1786_1_1176 e)

private theorem ec12990_1786_1_1185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_484 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_484 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec12990_1786_1_484 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_484 e) (ec12990_1786_1_1183 e ec_h0))

private theorem ec12990_1786_1_1186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_178 (ec12990_1786_1_771 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_178 (ec12990_1786_1_281 e) (ec12990_1786_1_771 e) (ec12990_1786_1_1182 e)

private theorem ec12990_1786_1_1187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (ec12990_1786_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_314 ec12990_1786_1_178) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1048 e ec12990_1786_1_178 (ec12990_1786_1_281 e) (ec12990_1786_1_771 e) (ec12990_1786_1_1182 e)

private theorem ec12990_1786_1_1188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_398 (ec12990_1786_1_1088 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_398 (ec12990_1786_1_374 e) (ec12990_1786_1_1088 e) (ec12990_1786_1_1179 e)

private theorem ec12990_1786_1_1189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_389 (ec12990_1786_1_1089 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_389 (ec12990_1786_1_155 e) (ec12990_1786_1_1089 e) (ec12990_1786_1_1180 e)

private theorem ec12990_1786_1_1190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_142 (ec12990_1786_1_671 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_142 (ec12990_1786_1_306 e) (ec12990_1786_1_671 e) (ec12990_1786_1_1186 e)

private theorem ec12990_1786_1_1191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_93 (ec12990_1786_1_488 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_93 ec12990_1786_1_270 (ec12990_1786_1_488 e) (ec12990_1786_1_1190 e)

private theorem ec12990_1786_1_1192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_122 e) ec12990_1786_1_465 → @LE.le Real Real.instLE (ec12990_1786_1_155 e) (ec12990_1786_1_122 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_664 ec12990_1786_1_465) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1129 e (ec12990_1786_1_155 e) (ec12990_1786_1_122 e) ec12990_1786_1_664 ec12990_1786_1_465 (ec12990_1786_1_1121 e ec12990_1786_1_389 (ec12990_1786_1_155 e) (ec12990_1786_1_1089 e) (ec12990_1786_1_1180 e))

private theorem ec12990_1786_1_1193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (ec12990_1786_1_346 e) ec12990_1786_1_893 → @Eq Real (ec12990_1786_1_374 e) (ec12990_1786_1_346 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_685 ec12990_1786_1_893) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1110 e (ec12990_1786_1_374 e) (ec12990_1786_1_346 e) ec12990_1786_1_685 ec12990_1786_1_893 (ec12990_1786_1_1106 e ec12990_1786_1_398 (ec12990_1786_1_374 e) (ec12990_1786_1_1088 e) (ec12990_1786_1_1179 e))

private theorem ec12990_1786_1_1194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_653 e) ec12990_1786_1_678 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_155 e) (ec12990_1786_1_653 e)) (Nat.add ec12990_1786_1_667 ec12990_1786_1_678) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1130 e (ec12990_1786_1_155 e) (ec12990_1786_1_653 e) ec12990_1786_1_667 ec12990_1786_1_678 (ec12990_1786_1_1120 e ec12990_1786_1_389 (ec12990_1786_1_155 e) (ec12990_1786_1_1089 e) (ec12990_1786_1_1180 e))

private theorem ec12990_1786_1_1195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (ec12990_1786_1_122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_314 ec12990_1786_1_44) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1048 e ec12990_1786_1_44 (ec12990_1786_1_122 e) (ec12990_1786_1_394 e) (ec12990_1786_1_1191 e)

private theorem ec12990_1786_1_1196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_44 (ec12990_1786_1_394 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_44 (ec12990_1786_1_122 e) (ec12990_1786_1_394 e) (ec12990_1786_1_1191 e)

private theorem ec12990_1786_1_1197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_122 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_314 ec12990_1786_1_44) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1047 e ec12990_1786_1_44 (ec12990_1786_1_122 e) (ec12990_1786_1_394 e) (ec12990_1786_1_1191 e)

private theorem ec12990_1786_1_1198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1786_1_270)) (Nat.mul (nat_lit 100) ec12990_1786_1_373) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1049 e ec12990_1786_1_270 ec12990_1786_1_373 (nat_lit 100) (ec12990_1786_1_1047 e ec12990_1786_1_93 ec12990_1786_1_270 (ec12990_1786_1_488 e) (ec12990_1786_1_1190 e))

private theorem ec12990_1786_1_1199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec12990_1786_1_270) (Nat.mul (nat_lit 3) ec12990_1786_1_369) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1056 e ec12990_1786_1_270 ec12990_1786_1_369 (nat_lit 3) (ec12990_1786_1_1048 e ec12990_1786_1_93 ec12990_1786_1_270 (ec12990_1786_1_488 e) (ec12990_1786_1_1190 e))

private theorem ec12990_1786_1_1200 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1786_1_622 e).1 (ec12990_1786_1_1168 e) (ec12990_1786_1_1183 e ec_h0)

private theorem ec12990_1786_1_1201 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_255 e) (ec12990_1786_1_484 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_484 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_1786_1_622 e).2.2.2.2.2.2.2.2.2.2.1 (ec12990_1786_1_1200 e ec_h0)

private theorem ec12990_1786_1_1202 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec12990_1786_1_647 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec12990_1786_1_28 e))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec12990_1786_1_647 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 3) (ec12990_1786_1_28 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_43 (nat_lit 3) (ec12990_1786_1_647 e) (ec12990_1786_1_28 e) (ec12990_1786_1_1200 e ec_h0)

private theorem ec12990_1786_1_1203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_727) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1053 e ec12990_1786_1_727 Bool.false (nat_lit 65535999) (ec12990_1786_1_1051 e (ec12990_1786_1_152 e) (ec12990_1786_1_297 e) ec12990_1786_1_483 ec12990_1786_1_409 (ec12990_1786_1_1049 e (ec12990_1786_1_112 e) ec12990_1786_1_470 (nat_lit 10) (ec12990_1786_1_1047 e ec12990_1786_1_299 (ec12990_1786_1_112 e) (ec12990_1786_1_1031 e) (ec12990_1786_1_1043 e))) (ec12990_1786_1_1048 e ec12990_1786_1_217 (ec12990_1786_1_297 e) (ec12990_1786_1_917 e) (ec12990_1786_1_1178 e)) (ec12990_1786_1_242 e))

private theorem ec12990_1786_1_1204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec12990_1786_1_647 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec12990_1786_1_584 e))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec12990_1786_1_647 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec12990_1786_1_584 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_43 (nat_lit 1) (ec12990_1786_1_647 e) (ec12990_1786_1_584 e) (ec12990_1786_1_1200 e ec_h0)

private theorem ec12990_1786_1_1205 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec12990_1786_1_326 e) (ec12990_1786_1_653 e) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_1786_1_647 e) (ec12990_1786_1_52 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_1786_1_647 e) (ec12990_1786_1_52 e)) (ec12990_1786_1_653 e) (ec12990_1786_1_326 e) (ec12990_1786_1_1202 e ec_h0)

private theorem ec12990_1786_1_1206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (ec12990_1786_1_653 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 ec12990_1786_1_385) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e ec12990_1786_1_385 (ec12990_1786_1_653 e) (ec12990_1786_1_1079 e) (ec12990_1786_1_1188 e)

private theorem ec12990_1786_1_1207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_385 (ec12990_1786_1_1079 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_385 (ec12990_1786_1_653 e) (ec12990_1786_1_1079 e) (ec12990_1786_1_1188 e)

private theorem ec12990_1786_1_1208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_653 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 ec12990_1786_1_385) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1106 e ec12990_1786_1_385 (ec12990_1786_1_653 e) (ec12990_1786_1_1079 e) (ec12990_1786_1_1188 e)

private theorem ec12990_1786_1_1209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) ec12990_1786_1_3 ec12990_1786_1_181 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1044 e ec12990_1786_1_3 (ec12990_1786_1_303 e) ec12990_1786_1_181 (ec12990_1786_1_1196 e)

private theorem ec12990_1786_1_1210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_303 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_314 ec12990_1786_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1047 e ec12990_1786_1_3 (ec12990_1786_1_303 e) ec12990_1786_1_181 (ec12990_1786_1_1196 e)

private theorem ec12990_1786_1_1211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (ec12990_1786_1_303 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_314 ec12990_1786_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1048 e ec12990_1786_1_3 (ec12990_1786_1_303 e) ec12990_1786_1_181 (ec12990_1786_1_1196 e)

private theorem ec12990_1786_1_1212 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_1786_1_122 e))) (Nat.mul (nat_lit 1000) ec12990_1786_1_353) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1049 e (ec12990_1786_1_122 e) ec12990_1786_1_353 (nat_lit 1000) (ec12990_1786_1_1197 e)

private theorem ec12990_1786_1_1213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_722 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_383) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_383 (ec12990_1786_1_722 e) (ec12990_1786_1_1078 e) (ec12990_1786_1_1189 e)

private theorem ec12990_1786_1_1214 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_722 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_383) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_383 (ec12990_1786_1_722 e) (ec12990_1786_1_1078 e) (ec12990_1786_1_1189 e)

private theorem ec12990_1786_1_1215 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_383 (ec12990_1786_1_1078 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_383 (ec12990_1786_1_722 e) (ec12990_1786_1_1078 e) (ec12990_1786_1_1189 e)

private theorem ec12990_1786_1_1216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) ec12990_1786_1_103 ec12990_1786_1_335 → @LT.lt Real Real.instLT ec12990_1786_1_280 ec12990_1786_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_380 ec12990_1786_1_335) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1055 e ec12990_1786_1_280 ec12990_1786_1_103 ec12990_1786_1_380 ec12990_1786_1_335 (ec12990_1786_1_1198 e)

private theorem ec12990_1786_1_1217 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_457 (ec12990_1786_1_1138 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_457 ec12990_1786_1_36 (ec12990_1786_1_1138 e) (ec12990_1786_1_1184 e)

private theorem ec12990_1786_1_1218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) ec12990_1786_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_457) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_457 ec12990_1786_1_36 (ec12990_1786_1_1138 e) (ec12990_1786_1_1184 e)

private theorem ec12990_1786_1_1219 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_457) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_457 ec12990_1786_1_36 (ec12990_1786_1_1138 e) (ec12990_1786_1_1184 e)

private theorem ec12990_1786_1_1220 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec12990_1786_1_347 (ec12990_1786_1_303 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4002640) ec12990_1786_1_143 (ec12990_1786_1_670 e) (Nat.add ec12990_1786_1_518 ec12990_1786_1_449) ec12990_1786_1_347 (ec12990_1786_1_303 e) (Nat.add ec12990_1786_1_219 ec12990_1786_1_247) (ec12990_1786_1_153 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec12990_1786_1_715 e) ec12990_1786_1_113 ec12990_1786_1_289 ec12990_1786_1_219 ec12990_1786_1_247 (ec12990_1786_1_717 e ec12990_1786_1_48 ec12990_1786_1_113 (ec12990_1786_1_397 e) (ec12990_1786_1_963 e)) (ec12990_1786_1_720 e ec12990_1786_1_270 ec12990_1786_1_240 (nat_lit 64) (ec12990_1786_1_717 e ec12990_1786_1_87 ec12990_1786_1_270 (ec12990_1786_1_489 e) (ec12990_1786_1_711 e)))) (ec12990_1786_1_714 e (nat_lit 1) (ec12990_1786_1_303 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec12990_1786_1_1037 e)) (nat_lit 9) ((by decide +kernel)) (ec12990_1786_1_725 e ec12990_1786_1_518 ec12990_1786_1_449 Bool.true Bool.true (ec12990_1786_1_725 e ec12990_1786_1_261 ec12990_1786_1_384 Bool.false Bool.true (ec12990_1786_1_719 e ec12990_1786_1_237 Bool.false (nat_lit 9) (ec12990_1786_1_724 e ec12990_1786_1_113 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_220 (nat_lit 0) (ec12990_1786_1_714 e ec12990_1786_1_48 ec12990_1786_1_113 (ec12990_1786_1_397 e) (ec12990_1786_1_963 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec12990_1786_1_715 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec12990_1786_1_113 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec12990_1786_1_719 e ec12990_1786_1_363 Bool.true (nat_lit 63) (ec12990_1786_1_723 e ec12990_1786_1_286 ec12990_1786_1_102 ec12990_1786_1_252 ec12990_1786_1_226 (ec12990_1786_1_721 e ec12990_1786_1_270 ec12990_1786_1_238 (nat_lit 10) (ec12990_1786_1_714 e ec12990_1786_1_87 ec12990_1786_1_270 (ec12990_1786_1_489 e) (ec12990_1786_1_711 e))) (ec12990_1786_1_720 e ec12990_1786_1_65 ec12990_1786_1_200 (nat_lit 7) (ec12990_1786_1_1036 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec12990_1786_1_57 ec12990_1786_1_377 (Nat.add ec12990_1786_1_169 ec12990_1786_1_130) ec12990_1786_1_286 ec12990_1786_1_102 (Nat.mul (nat_lit 10) ec12990_1786_1_147) (Nat.mul (nat_lit 7) ec12990_1786_1_94) (ec12990_1786_1_420 ec12990_1786_1_270 ec12990_1786_1_147 (nat_lit 10) (ec12990_1786_1_412 ec12990_1786_1_29 ec12990_1786_1_270 ec12990_1786_1_176 ec12990_1786_1_413)) (ec12990_1786_1_417 ec12990_1786_1_65 ec12990_1786_1_94 (nat_lit 7) (ec12990_1786_1_414 (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec12990_1786_1_773)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec12990_1786_1_411 ec12990_1786_1_280 ec12990_1786_1_103 ec12990_1786_1_169 ec12990_1786_1_130 (ec12990_1786_1_417 ec12990_1786_1_270 ec12990_1786_1_150 (nat_lit 100) (ec12990_1786_1_414 ec12990_1786_1_29 ec12990_1786_1_270 ec12990_1786_1_176 ec12990_1786_1_413)) (ec12990_1786_1_420 ec12990_1786_1_65 ec12990_1786_1_91 (nat_lit 70) (ec12990_1786_1_412 (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec12990_1786_1_773)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec12990_1786_1_725 e ec12990_1786_1_328 ec12990_1786_1_244 Bool.false Bool.true (ec12990_1786_1_719 e ec12990_1786_1_311 Bool.false (nat_lit 9) (ec12990_1786_1_724 e ec12990_1786_1_101 (ec12990_1786_1_303 e) ec12990_1786_1_218 ec12990_1786_1_162 (ec12990_1786_1_721 e ec12990_1786_1_65 ec12990_1786_1_202 (nat_lit 100000) (ec12990_1786_1_714 e ec12990_1786_1_30 ec12990_1786_1_65 (ec12990_1786_1_332 e) (ec12990_1786_1_1009 e))) (ec12990_1786_1_717 e (nat_lit 1) (ec12990_1786_1_303 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec12990_1786_1_1037 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 404004) ec12990_1786_1_86 (ec12990_1786_1_495 e) (Nat.add ec12990_1786_1_331 ec12990_1786_1_296) ec12990_1786_1_101 (ec12990_1786_1_303 e) (Nat.mul (nat_lit 100000) ec12990_1786_1_173) (ec12990_1786_1_106 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_1786_1_570 e) ec12990_1786_1_65 ec12990_1786_1_173 (nat_lit 100000) (ec12990_1786_1_557 e ec12990_1786_1_20 ec12990_1786_1_65 (ec12990_1786_1_333 e) (ec12990_1786_1_892 e))) (ec12990_1786_1_558 e (nat_lit 1) (ec12990_1786_1_303 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec12990_1786_1_967 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_1786_1_570 e) ec12990_1786_1_331 ec12990_1786_1_296 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_1786_1_570 e) ec12990_1786_1_313 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_1786_1_570 e) ec12990_1786_1_115 (ec12990_1786_1_122 e) ec12990_1786_1_203 ec12990_1786_1_193 (ec12990_1786_1_573 e ec12990_1786_1_65 ec12990_1786_1_161 (nat_lit 100) (ec12990_1786_1_558 e ec12990_1786_1_20 ec12990_1786_1_65 (ec12990_1786_1_333 e) (ec12990_1786_1_892 e))) (ec12990_1786_1_557 e ec12990_1786_1_45 (ec12990_1786_1_122 e) (ec12990_1786_1_391 e) (ec12990_1786_1_561 e)) (ec12990_1786_1_134 ec12990_1786_1_274 (ec12990_1786_1_122 e) (ec12990_1786_1_134 ec12990_1786_1_251 ec12990_1786_1_274 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec12990_1786_1_251 ec12990_1786_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec12990_1786_1_251 ec12990_1786_1_65 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec12990_1786_1_274 ec12990_1786_1_251 ec12990_1786_1_258.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec12990_1786_1_263 (ec12990_1786_1_72 e) (ec12990_1786_1_32 e ec_h0) ec12990_1786_1_264)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_1786_1_570 e) (ec12990_1786_1_157 e) (ec12990_1786_1_303 e) ec12990_1786_1_225 ec12990_1786_1_146 (ec12990_1786_1_573 e (ec12990_1786_1_122 e) ec12990_1786_1_194 (nat_lit 1000) (ec12990_1786_1_558 e ec12990_1786_1_45 (ec12990_1786_1_122 e) (ec12990_1786_1_391 e) (ec12990_1786_1_561 e))) (ec12990_1786_1_557 e (nat_lit 1) (ec12990_1786_1_303 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec12990_1786_1_967 e)) (ec12990_1786_1_243 e)))))) (ec12990_1786_1_719 e ec12990_1786_1_216 Bool.true (nat_lit 999551) (ec12990_1786_1_723 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 (nat_lit 0) ec12990_1786_1_200 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_1786_1_715 e)) (ec12990_1786_1_1036 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec12990_1786_1_1221 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) ec12990_1786_1_703 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_733 ec12990_1786_1_703) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1052 e ec12990_1786_1_733 ec12990_1786_1_703 Bool.false Bool.false (ec12990_1786_1_1203 e)

private theorem ec12990_1786_1_1222 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_273 e) (ec12990_1786_1_112 e)) (Nat.add ec12990_1786_1_691 ec12990_1786_1_696) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1116 e (ec12990_1786_1_273 e) (ec12990_1786_1_112 e) ec12990_1786_1_691 ec12990_1786_1_696 (ec12990_1786_1_1107 e ec12990_1786_1_407 (ec12990_1786_1_273 e) (ec12990_1786_1_1096 e) (ec12990_1786_1_1173 e)) (ec12990_1786_1_1172 e)

private theorem ec12990_1786_1_1223 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_306 e) (ec12990_1786_1_112 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_378 ec12990_1786_1_468) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1050 e (ec12990_1786_1_306 e) (ec12990_1786_1_112 e) ec12990_1786_1_378 ec12990_1786_1_468 (ec12990_1786_1_1047 e ec12990_1786_1_142 (ec12990_1786_1_306 e) (ec12990_1786_1_671 e) (ec12990_1786_1_1186 e)) (ec12990_1786_1_1048 e ec12990_1786_1_299 (ec12990_1786_1_112 e) (ec12990_1786_1_1031 e) (ec12990_1786_1_1043 e))

private theorem ec12990_1786_1_1224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_1786_1_281 e) ec12990_1786_1_121 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_1786_1_281 e) ec12990_1786_1_121) (ec12990_1786_1_303 e) ec12990_1786_1_347 (ec12990_1786_1_43 (nat_lit 64) (ec12990_1786_1_281 e) ec12990_1786_1_65 ((ec12990_1786_1_230 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_263 (ec12990_1786_1_72 e) ec12990_1786_1_264 (ec12990_1786_1_32 e ec_h0)))) (ec12990_1786_1_1220 e ec_h0)

private theorem ec12990_1786_1_1225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec12990_1786_1_121 (ec12990_1786_1_281 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec12990_1786_1_281 e) ec12990_1786_1_121 (ec12990_1786_1_1224 e ec_h0)

private theorem ec12990_1786_1_1226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_378 ec12990_1786_1_468) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1223 e (ec12990_1786_1_526 e ec_h0)

private theorem ec12990_1786_1_1227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_314 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1047 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032710798190703894855680)) (ec12990_1786_1_1209 e)

private theorem ec12990_1786_1_1228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) ec12990_1786_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_314 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1048 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032710798190703894855680)) (ec12990_1786_1_1209 e)

private theorem ec12990_1786_1_1229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1786_1_303 e))) (Nat.mul (nat_lit 65536) ec12990_1786_1_344) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1049 e (ec12990_1786_1_303 e) ec12990_1786_1_344 (nat_lit 65536) (ec12990_1786_1_1210 e)

private theorem ec12990_1786_1_1230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (ec12990_1786_1_303 e) ec12990_1786_1_339 → @Eq Real (ec12990_1786_1_303 e) (ec12990_1786_1_157 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_367 ec12990_1786_1_339) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1051 e (ec12990_1786_1_157 e) (ec12990_1786_1_303 e) ec12990_1786_1_367 ec12990_1786_1_339 (ec12990_1786_1_1212 e)

private theorem ec12990_1786_1_1231 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) ec12990_1786_1_278 ec12990_1786_1_568 → @LE.le Real Real.instLE ec12990_1786_1_74 ec12990_1786_1_278 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_757 ec12990_1786_1_568) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1160 e ec12990_1786_1_74 ec12990_1786_1_278 ec12990_1786_1_757 ec12990_1786_1_568 (ec12990_1786_1_1153 e ec12990_1786_1_35 ec12990_1786_1_754 (nat_lit 256) (ec12990_1786_1_1148 e ec12990_1786_1_475 ec12990_1786_1_35 (ec12990_1786_1_1139 e) (ec12990_1786_1_1176 e)))

private theorem ec12990_1786_1_1232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec12990_1786_1_116 (ec12990_1786_1_484 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 32) ec12990_1786_1_124 (ec12990_1786_1_799 e) (Nat.add ec12990_1786_1_325 ec12990_1786_1_637) ec12990_1786_1_116 (ec12990_1786_1_484 e) (Nat.mul (nat_lit 5) ec12990_1786_1_164) (ec12990_1786_1_158 ec12990_1786_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_1786_1_820 e) ec12990_1786_1_65 ec12990_1786_1_164 (nat_lit 5) (ec12990_1786_1_821 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec12990_1786_1_1080 e))) (ec12990_1786_1_819 e ec12990_1786_1_0 (ec12990_1786_1_484 e) ec12990_1786_1_180 (ec12990_1786_1_1065 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec12990_1786_1_826 e ec12990_1786_1_325 ec12990_1786_1_637 Bool.false Bool.false (ec12990_1786_1_825 e ec12990_1786_1_118 (ec12990_1786_1_323 e) ec12990_1786_1_205 ec12990_1786_1_215 (ec12990_1786_1_860 e (nat_lit 2) (ec12990_1786_1_1091 e)) (ec12990_1786_1_821 e ec12990_1786_1_63 (ec12990_1786_1_323 e) (ec12990_1786_1_602 e) (ec12990_1786_1_1005 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec12990_1786_1_97 (ec12990_1786_1_480 e) (Nat.add ec12990_1786_1_307 ec12990_1786_1_315) ec12990_1786_1_118 (ec12990_1786_1_323 e) (Nat.mul (nat_lit 2) ec12990_1786_1_135) (ec12990_1786_1_119 ec12990_1786_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_1786_1_554 e) ec12990_1786_1_65 ec12990_1786_1_135 (nat_lit 2) (ec12990_1786_1_556 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec12990_1786_1_966 e))) (ec12990_1786_1_548 e ec12990_1786_1_26 (ec12990_1786_1_323 e) ec12990_1786_1_171 (ec12990_1786_1_888 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_1786_1_554 e) ec12990_1786_1_307 ec12990_1786_1_315 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_1786_1_554 e) ec12990_1786_1_279 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_1786_1_554 e) ec12990_1786_1_65 (ec12990_1786_1_28 e) ec12990_1786_1_128 ec12990_1786_1_210 (ec12990_1786_1_548 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec12990_1786_1_966 e)) (ec12990_1786_1_556 e ec12990_1786_1_41 (ec12990_1786_1_28 e) (ec12990_1786_1_422 e) (ec12990_1786_1_549 e)) (ec12990_1786_1_39 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_1786_1_554 e) (ec12990_1786_1_60 e) (ec12990_1786_1_323 e) ec12990_1786_1_223 ec12990_1786_1_175 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_1786_1_554 e) (ec12990_1786_1_28 e) ec12990_1786_1_192 (nat_lit 2) (ec12990_1786_1_548 e ec12990_1786_1_41 (ec12990_1786_1_28 e) (ec12990_1786_1_422 e) (ec12990_1786_1_549 e))) (ec12990_1786_1_556 e ec12990_1786_1_26 (ec12990_1786_1_323 e) ec12990_1786_1_171 (ec12990_1786_1_888 e)) (ec12990_1786_1_552 e))))) (ec12990_1786_1_826 e ec12990_1786_1_342 ec12990_1786_1_431 Bool.false Bool.false (ec12990_1786_1_825 e ec12990_1786_1_109 ec12990_1786_1_254 ec12990_1786_1_198 ec12990_1786_1_241 (ec12990_1786_1_860 e (nat_lit 3) (ec12990_1786_1_1091 e)) (ec12990_1786_1_821 e ec12990_1786_1_80 ec12990_1786_1_254 (ec12990_1786_1_743 e) (ec12990_1786_1_823 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec12990_1786_1_254 ec12990_1786_1_109 ec12990_1786_1_343)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_1786_1_820 e) (ec12990_1786_1_453 e) (ec12990_1786_1_484 e) ec12990_1786_1_354 ec12990_1786_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec12990_1786_1_820 e) (ec12990_1786_1_323 e) ec12990_1786_1_254 ec12990_1786_1_214 ec12990_1786_1_239 (ec12990_1786_1_819 e ec12990_1786_1_63 (ec12990_1786_1_323 e) (ec12990_1786_1_602 e) (ec12990_1786_1_1005 e)) (ec12990_1786_1_819 e ec12990_1786_1_80 ec12990_1786_1_254 (ec12990_1786_1_743 e) (ec12990_1786_1_823 e))) (ec12990_1786_1_821 e ec12990_1786_1_0 (ec12990_1786_1_484 e) ec12990_1786_1_180 (ec12990_1786_1_1065 e)) (ec12990_1786_1_452 e))))

private theorem ec12990_1786_1_1233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_1786_1_65) (Nat.mul (nat_lit 70) ec12990_1786_1_322) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1059 e (nat_lit 70) (ec12990_1786_1_1228 e)

private theorem ec12990_1786_1_1234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_1786_1_65)) (Nat.mul (nat_lit 18446744073709551616) ec12990_1786_1_324) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1049 e ec12990_1786_1_65 ec12990_1786_1_324 (nat_lit 18446744073709551616) (ec12990_1786_1_1227 e)

private theorem ec12990_1786_1_1235 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_1786_1_65) (Nat.mul (nat_lit 1048576) ec12990_1786_1_322) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1059 e (nat_lit 1048576) (ec12990_1786_1_1228 e)

private theorem ec12990_1786_1_1236 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.mul (Nat.succ (nat_lit 655359999)) ec12990_1786_1_688) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1053 e ec12990_1786_1_688 Bool.false (nat_lit 655359999) (ec12990_1786_1_1226 e ec_h0)

private theorem ec12990_1786_1_1237 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (ec12990_1786_1_349 e) ec12990_1786_1_598 → @LT.lt Real Real.instLT (ec12990_1786_1_312 e) (ec12990_1786_1_349 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_357 ec12990_1786_1_598) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1055 e (ec12990_1786_1_312 e) (ec12990_1786_1_349 e) ec12990_1786_1_357 ec12990_1786_1_598 (ec12990_1786_1_1229 e)

private theorem ec12990_1786_1_1238 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (ec12990_1786_1_704 e) ec12990_1786_1_765 → @LE.le Real Real.instLE (ec12990_1786_1_653 e) (ec12990_1786_1_704 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_677 ec12990_1786_1_765) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1113 e (ec12990_1786_1_653 e) (ec12990_1786_1_704 e) ec12990_1786_1_677 ec12990_1786_1_765 (ec12990_1786_1_1208 e)

private theorem ec12990_1786_1_1239 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_705 e) ec12990_1786_1_877 → @Eq Real (ec12990_1786_1_722 e) (ec12990_1786_1_705 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_658 ec12990_1786_1_877) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1127 e (ec12990_1786_1_722 e) (ec12990_1786_1_705 e) ec12990_1786_1_658 ec12990_1786_1_877 (ec12990_1786_1_1213 e)

private theorem ec12990_1786_1_1240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add (nat_lit 0) ec12990_1786_1_322) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1055 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 (nat_lit 0) ec12990_1786_1_322 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_1786_1_1045 e)) (ec12990_1786_1_1228 e)

private theorem ec12990_1786_1_1241 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add (nat_lit 0) ec12990_1786_1_322) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1240 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec12990_1786_1_1242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_634 e) (Nat.add ec12990_1786_1_145 ec12990_1786_1_129) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_1786_1_634 e) ec12990_1786_1_116 (ec12990_1786_1_484 e) ec12990_1786_1_145 ec12990_1786_1_129 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_1786_1_634 e) ec12990_1786_1_65 ec12990_1786_1_85 (nat_lit 5) (ec12990_1786_1_633 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec12990_1786_1_932 e))) (ec12990_1786_1_632 e ec12990_1786_1_9 (ec12990_1786_1_484 e) ec12990_1786_1_170 (ec12990_1786_1_631 e)) (ec12990_1786_1_1232 e ec_h0)

private theorem ec12990_1786_1_1243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (ec12990_1786_1_281 e) ec12990_1786_1_387 → @LT.lt Real Real.instLT ec12990_1786_1_121 (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_336 ec12990_1786_1_387) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1055 e ec12990_1786_1_121 (ec12990_1786_1_281 e) ec12990_1786_1_336 ec12990_1786_1_387 (ec12990_1786_1_1234 e)

private theorem ec12990_1786_1_1244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_1786_1_36) (Nat.mul (nat_lit 2) ec12990_1786_1_749) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1158 e ec12990_1786_1_36 ec12990_1786_1_749 (nat_lit 2) (ec12990_1786_1_1218 e)

private theorem ec12990_1786_1_1245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_348 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 ec12990_1786_1_376) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1106 e ec12990_1786_1_376 (ec12990_1786_1_348 e) (ec12990_1786_1_1075 e) (ec12990_1786_1_1207 e)

private theorem ec12990_1786_1_1246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (ec12990_1786_1_348 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 ec12990_1786_1_376) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e ec12990_1786_1_376 (ec12990_1786_1_348 e) (ec12990_1786_1_1075 e) (ec12990_1786_1_1207 e)

private theorem ec12990_1786_1_1247 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_376 (ec12990_1786_1_1075 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_376 (ec12990_1786_1_348 e) (ec12990_1786_1_1075 e) (ec12990_1786_1_1207 e)

private theorem ec12990_1786_1_1248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_634 e) ec12990_1786_1_190 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_634 e) (Nat.add ec12990_1786_1_249 ec12990_1786_1_190) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_1786_1_634 e) ec12990_1786_1_249 ec12990_1786_1_190 Bool.false Bool.true (ec12990_1786_1_1242 e ec_h0)

private theorem ec12990_1786_1_1249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) ec12990_1786_1_270 ec12990_1786_1_545 → @Eq Real ec12990_1786_1_36 ec12990_1786_1_270 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_750 ec12990_1786_1_545) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1156 e ec12990_1786_1_36 ec12990_1786_1_270 ec12990_1786_1_750 ec12990_1786_1_545 (ec12990_1786_1_1219 e)

private theorem ec12990_1786_1_1250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_371) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_371 (ec12990_1786_1_647 e) (ec12990_1786_1_1072 e) (ec12990_1786_1_1215 e)

private theorem ec12990_1786_1_1251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_371 (ec12990_1786_1_1072 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_371 (ec12990_1786_1_647 e) (ec12990_1786_1_1072 e) (ec12990_1786_1_1215 e)

private theorem ec12990_1786_1_1252 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_647 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_371) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_371 (ec12990_1786_1_647 e) (ec12990_1786_1_1072 e) (ec12990_1786_1_1215 e)

private theorem ec12990_1786_1_1253 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_297 e) (ec12990_1786_1_47 e))) (Nat.add ec12990_1786_1_410 ec12990_1786_1_421) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec12990_1786_1_1045 e) (ec12990_1786_1_297 e) (ec12990_1786_1_47 e) ec12990_1786_1_410 ec12990_1786_1_421 (ec12990_1786_1_1047 e ec12990_1786_1_217 (ec12990_1786_1_297 e) (ec12990_1786_1_917 e) (ec12990_1786_1_1178 e)) (ec12990_1786_1_1047 e ec12990_1786_1_232 (ec12990_1786_1_47 e) (ec12990_1786_1_942 e) (ec12990_1786_1_1177 e))

private theorem ec12990_1786_1_1254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1786_1_364 e) (ec12990_1786_1_722 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_395 ec12990_1786_1_428) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1055 e (ec12990_1786_1_364 e) (ec12990_1786_1_722 e) ec12990_1786_1_395 ec12990_1786_1_428 (ec12990_1786_1_1047 e ec12990_1786_1_195 (ec12990_1786_1_364 e) (ec12990_1786_1_849 e) (ec12990_1786_1_1181 e)) (ec12990_1786_1_1048 e ec12990_1786_1_245 (ec12990_1786_1_722 e) (ec12990_1786_1_959 e) (ec12990_1786_1_1175 e))

private theorem ec12990_1786_1_1255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.mul (Nat.succ (nat_lit 12089258177699547673213534207)) ec12990_1786_1_337) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1053 e ec12990_1786_1_337 Bool.true (nat_lit 12089258177699547673213534207) (ec12990_1786_1_1241 e)

private theorem ec12990_1786_1_1256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_722 e) (ec12990_1786_1_705 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_426 ec12990_1786_1_730) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec12990_1786_1_1045 e) (ec12990_1786_1_722 e) (ec12990_1786_1_705 e) ec12990_1786_1_426 ec12990_1786_1_730 (ec12990_1786_1_1047 e ec12990_1786_1_245 (ec12990_1786_1_722 e) (ec12990_1786_1_959 e) (ec12990_1786_1_1175 e)) (ec12990_1786_1_1054 e (ec12990_1786_1_155 e) (ec12990_1786_1_653 e) ec12990_1786_1_446 ec12990_1786_1_463 (ec12990_1786_1_1048 e ec12990_1786_1_268 (ec12990_1786_1_155 e) (ec12990_1786_1_1001 e) (ec12990_1786_1_1170 e)) (ec12990_1786_1_1048 e ec12990_1786_1_290 (ec12990_1786_1_653 e) (ec12990_1786_1_1007 e) (ec12990_1786_1_1165 e)))

private theorem ec12990_1786_1_1257 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_634 e) (Nat.add ec12990_1786_1_249 ec12990_1786_1_190) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1248 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_1786_1_634 e) ec12990_1786_1_137 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_1786_1_634 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 (nat_lit 0) ec12990_1786_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_1786_1_634 e)) (ec12990_1786_1_976 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec12990_1786_1_1258 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (ec12990_1786_1_364 e) ec12990_1786_1_393 → @Eq Real (ec12990_1786_1_364 e) (ec12990_1786_1_341 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_682 ec12990_1786_1_393) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1051 e (ec12990_1786_1_341 e) (ec12990_1786_1_364 e) ec12990_1786_1_682 ec12990_1786_1_393 (ec12990_1786_1_1253 e)

private theorem ec12990_1786_1_1259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) ec12990_1786_1_644 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_361 ec12990_1786_1_644) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1052 e ec12990_1786_1_361 ec12990_1786_1_644 Bool.true Bool.false (ec12990_1786_1_1255 e)

private theorem ec12990_1786_1_1260 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) ec12990_1786_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_448) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_448 ec12990_1786_1_34 (ec12990_1786_1_1135 e) (ec12990_1786_1_1217 e)

private theorem ec12990_1786_1_1261 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_34) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_448) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_448 ec12990_1786_1_34 (ec12990_1786_1_1135 e) (ec12990_1786_1_1217 e)

private theorem ec12990_1786_1_1262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_448 (ec12990_1786_1_1135 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_448 ec12990_1786_1_34 (ec12990_1786_1_1135 e) (ec12990_1786_1_1217 e)

private theorem ec12990_1786_1_1263 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec12990_1786_1_65 (ec12990_1786_1_484 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 24) ec12990_1786_1_49 (ec12990_1786_1_600 e) (Nat.add ec12990_1786_1_249 ec12990_1786_1_190) ec12990_1786_1_65 (ec12990_1786_1_484 e) ec12990_1786_1_88 (ec12990_1786_1_67 ec12990_1786_1_9) (ec12990_1786_1_976 e) (ec12990_1786_1_633 e ec12990_1786_1_9 (ec12990_1786_1_484 e) ec12990_1786_1_170 (ec12990_1786_1_631 e)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec12990_1786_1_1257 e ec_h0)

private theorem ec12990_1786_1_1264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_484 e) (ec12990_1786_1_71 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_484 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_71 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.false (ec12990_1786_1_484 e) (ec12990_1786_1_71 e)).2 (ec12990_1786_1_1263 e ec_h0)

private theorem ec12990_1786_1_1265 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (ec12990_1786_1_374 e) ec12990_1786_1_683 → @Eq Real (ec12990_1786_1_348 e) (ec12990_1786_1_374 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_662 ec12990_1786_1_683) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1110 e (ec12990_1786_1_348 e) (ec12990_1786_1_374 e) ec12990_1786_1_662 ec12990_1786_1_683 (ec12990_1786_1_1245 e)

private theorem ec12990_1786_1_1266 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) ec12990_1786_1_35 ec12990_1786_1_752 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec12990_1786_1_78 ec12990_1786_1_35) (Nat.add ec12990_1786_1_753 ec12990_1786_1_752) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1159 e ec12990_1786_1_78 ec12990_1786_1_35 ec12990_1786_1_753 ec12990_1786_1_752 (ec12990_1786_1_1244 e)

private theorem ec12990_1786_1_1267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_775 e) ec12990_1786_1_776 → @Eq Real (ec12990_1786_1_647 e) (ec12990_1786_1_775 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_649 ec12990_1786_1_776) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1127 e (ec12990_1786_1_647 e) (ec12990_1786_1_775 e) ec12990_1786_1_649 ec12990_1786_1_776 (ec12990_1786_1_1252 e)

private theorem ec12990_1786_1_1268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_155 e) (ec12990_1786_1_122 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_443 ec12990_1786_1_356) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1050 e (ec12990_1786_1_155 e) (ec12990_1786_1_122 e) ec12990_1786_1_443 ec12990_1786_1_356 (ec12990_1786_1_1047 e ec12990_1786_1_268 (ec12990_1786_1_155 e) (ec12990_1786_1_1001 e) (ec12990_1786_1_1170 e)) (ec12990_1786_1_1195 e)

private theorem ec12990_1786_1_1269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_443 ec12990_1786_1_356) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1268 e (ec12990_1786_1_718 e ec_h0)

private theorem ec12990_1786_1_1270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec12990_1786_1_265 e) (ec12990_1786_1_647 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec12990_1786_1_255 e) ec12990_1786_1_116 (ec12990_1786_1_484 e) (ec12990_1786_1_265 e) (ec12990_1786_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec12990_1786_1_255 e) (nat_lit 5) ec12990_1786_1_65 (ec12990_1786_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec12990_1786_1_350 e) (ec12990_1786_1_255 e) (ec12990_1786_1_350 e) (ec12990_1786_1_259 e ec12990_1786_1_65 (ec12990_1786_1_350 e) ec12990_1786_1_65 (ec12990_1786_1_350 e) (ec12990_1786_1_262 e) ec12990_1786_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec12990_1786_1_350 e))) (ec12990_1786_1_262 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec12990_1786_1_647 e)) (ec12990_1786_1_1168 e) (ec12990_1786_1_1232 e ec_h0)

private theorem ec12990_1786_1_1271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_155 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 ec12990_1786_1_365) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1106 e ec12990_1786_1_365 (ec12990_1786_1_155 e) (ec12990_1786_1_1074 e) (ec12990_1786_1_1247 e)

private theorem ec12990_1786_1_1272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (ec12990_1786_1_155 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 ec12990_1786_1_365) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e ec12990_1786_1_365 (ec12990_1786_1_155 e) (ec12990_1786_1_1074 e) (ec12990_1786_1_1247 e)

private theorem ec12990_1786_1_1273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_365 (ec12990_1786_1_1074 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_365 (ec12990_1786_1_155 e) (ec12990_1786_1_1074 e) (ec12990_1786_1_1247 e)

private theorem ec12990_1786_1_1274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_47 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_358) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_358 (ec12990_1786_1_47 e) (ec12990_1786_1_1068 e) (ec12990_1786_1_1251 e)

private theorem ec12990_1786_1_1275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_47 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_358) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_358 (ec12990_1786_1_47 e) (ec12990_1786_1_1068 e) (ec12990_1786_1_1251 e)

private theorem ec12990_1786_1_1276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_358 (ec12990_1786_1_1068 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_358 (ec12990_1786_1_47 e) (ec12990_1786_1_1068 e) (ec12990_1786_1_1251 e)

private theorem ec12990_1786_1_1277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_654) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1053 e ec12990_1786_1_654 Bool.false (nat_lit 65535999) (ec12990_1786_1_1269 e ec_h0)

private theorem ec12990_1786_1_1278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) ec12990_1786_1_172 ec12990_1786_1_929 → @Eq Real ec12990_1786_1_34 ec12990_1786_1_172 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_747 ec12990_1786_1_929) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1156 e ec12990_1786_1_34 ec12990_1786_1_172 ec12990_1786_1_747 ec12990_1786_1_929 (ec12990_1786_1_1261 e)

private theorem ec12990_1786_1_1279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (ec12990_1786_1_122 e) ec12990_1786_1_474 → @LE.le Real Real.instLE (ec12990_1786_1_155 e) (ec12990_1786_1_122 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_660 ec12990_1786_1_474) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1113 e (ec12990_1786_1_155 e) (ec12990_1786_1_122 e) ec12990_1786_1_660 ec12990_1786_1_474 (ec12990_1786_1_1271 e)

private theorem ec12990_1786_1_1280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) ec12990_1786_1_34 ec12990_1786_1_613 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_155 e) ec12990_1786_1_34) (Nat.add ec12990_1786_1_655 ec12990_1786_1_613) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1117 e ec12990_1786_1_34 ec12990_1786_1_655 ec12990_1786_1_613 (ec12990_1786_1_1272 e)

private theorem ec12990_1786_1_1281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) ec12990_1786_1_796 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_668 ec12990_1786_1_796) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1052 e ec12990_1786_1_668 ec12990_1786_1_796 Bool.false Bool.false (ec12990_1786_1_1277 e ec_h0)

private theorem ec12990_1786_1_1282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_155 e) (ec12990_1786_1_653 e)) (Nat.add ec12990_1786_1_667 ec12990_1786_1_678) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1194 e (ec12990_1786_1_1120 e ec12990_1786_1_400 (ec12990_1786_1_653 e) (ec12990_1786_1_1093 e) (ec12990_1786_1_1174 e))

private theorem ec12990_1786_1_1283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (ec12990_1786_1_653 e) ec12990_1786_1_675 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_155 e) (ec12990_1786_1_653 e)) (Nat.add ec12990_1786_1_655 ec12990_1786_1_675) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1117 e (ec12990_1786_1_653 e) ec12990_1786_1_655 ec12990_1786_1_675 (ec12990_1786_1_1272 e)

private theorem ec12990_1786_1_1284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_47 e) ec12990_1786_1_287) (Nat.add ec12990_1786_1_416 ec12990_1786_1_382) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1054 e (ec12990_1786_1_47 e) ec12990_1786_1_287 ec12990_1786_1_416 ec12990_1786_1_382 (ec12990_1786_1_1048 e ec12990_1786_1_232 (ec12990_1786_1_47 e) (ec12990_1786_1_942 e) (ec12990_1786_1_1177 e)) (ec12990_1786_1_1199 e)

private theorem ec12990_1786_1_1285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) ec12990_1786_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 ec12990_1786_1_355) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e ec12990_1786_1_355 ec12990_1786_1_35 (ec12990_1786_1_1071 e) (ec12990_1786_1_1273 e)

private theorem ec12990_1786_1_1286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 ec12990_1786_1_355) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1106 e ec12990_1786_1_355 ec12990_1786_1_35 (ec12990_1786_1_1071 e) (ec12990_1786_1_1273 e)

private theorem ec12990_1786_1_1287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_355 (ec12990_1786_1_1071 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_355 ec12990_1786_1_35 (ec12990_1786_1_1071 e) (ec12990_1786_1_1273 e)

private theorem ec12990_1786_1_1288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_117 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_429) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_429 (ec12990_1786_1_117 e) (ec12990_1786_1_1118 e) (ec12990_1786_1_1262 e)

private theorem ec12990_1786_1_1289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (ec12990_1786_1_117 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_429) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_429 (ec12990_1786_1_117 e) (ec12990_1786_1_1118 e) (ec12990_1786_1_1262 e)

private theorem ec12990_1786_1_1290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_429 (ec12990_1786_1_1118 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_429 (ec12990_1786_1_117 e) (ec12990_1786_1_1118 e) (ec12990_1786_1_1262 e)

private theorem ec12990_1786_1_1291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_297 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_338) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_338 (ec12990_1786_1_297 e) (ec12990_1786_1_1063 e) (ec12990_1786_1_1276 e)

private theorem ec12990_1786_1_1292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_338 (ec12990_1786_1_1063 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_338 (ec12990_1786_1_297 e) (ec12990_1786_1_1063 e) (ec12990_1786_1_1276 e)

private theorem ec12990_1786_1_1293 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_297 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_338) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_338 (ec12990_1786_1_297 e) (ec12990_1786_1_1063 e) (ec12990_1786_1_1276 e)

private theorem ec12990_1786_1_1294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_306 e) (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_388 ec12990_1786_1_381) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1051 e (ec12990_1786_1_281 e) (ec12990_1786_1_306 e) ec12990_1786_1_388 ec12990_1786_1_381 (ec12990_1786_1_1047 e ec12990_1786_1_178 (ec12990_1786_1_281 e) (ec12990_1786_1_771 e) (ec12990_1786_1_1182 e)) (ec12990_1786_1_1048 e ec12990_1786_1_142 (ec12990_1786_1_306 e) (ec12990_1786_1_671 e) (ec12990_1786_1_1186 e))

private theorem ec12990_1786_1_1295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_388 ec12990_1786_1_381) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1294 e (ec12990_1786_1_294 e)

private theorem ec12990_1786_1_1296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_1786_1_584 e))) (Nat.mul (nat_lit 2) ec12990_1786_1_577) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (Nat.add (Nat.add ec12990_1786_1_1141 ec12990_1786_1_1166) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec12990_1786_1_577) ec12990_1786_1_651)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (Nat.add ec12990_1786_1_1141 ec12990_1786_1_1166) s → @LE.le Real Real.instLE (ec12990_1786_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_1786_1_584 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) (Nat.add ec12990_1786_1_1141 ec12990_1786_1_1166) (ec12990_1786_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_1786_1_584 e)) ec12990_1786_1_651 (Nat.mul (nat_lit 2) ec12990_1786_1_577) (ec12990_1786_1_1250 e)

private theorem ec12990_1786_1_1297 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec12990_1786_1_35)) (Nat.mul (nat_lit 256) ec12990_1786_1_646) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1111 e ec12990_1786_1_35 ec12990_1786_1_646 (nat_lit 256) (ec12990_1786_1_1286 e)

private theorem ec12990_1786_1_1298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.mul (Nat.succ (nat_lit 655359999)) ec12990_1786_1_626) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1053 e ec12990_1786_1_626 Bool.false (nat_lit 655359999) (ec12990_1786_1_1295 e)

private theorem ec12990_1786_1_1299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_47 e)) ec12990_1786_1_642 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_297 e) (ec12990_1786_1_47 e))) (Nat.add ec12990_1786_1_630 ec12990_1786_1_642) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec12990_1786_1_1123 e) (ec12990_1786_1_297 e) (ec12990_1786_1_47 e) ec12990_1786_1_630 ec12990_1786_1_642 (ec12990_1786_1_1293 e)

private theorem ec12990_1786_1_1300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_653 e)) (ec12990_1786_1_317 ec12990_1786_1_290) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (Nat.add (Nat.add ec12990_1786_1_1015 ec12990_1786_1_1061) (Nat.mul (Nat.succ n) (Nat.add (ec12990_1786_1_317 ec12990_1786_1_290) (Nat.add ec12990_1786_1_416 ec12990_1786_1_382))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (Nat.add ec12990_1786_1_1015 ec12990_1786_1_1061) Bool.true → @LT.lt Real Real.instLT (ec12990_1786_1_326 e) (ec12990_1786_1_653 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e) (Nat.add ec12990_1786_1_1015 ec12990_1786_1_1061) (ec12990_1786_1_326 e) (ec12990_1786_1_653 e) (Nat.add ec12990_1786_1_416 ec12990_1786_1_382) (ec12990_1786_1_317 ec12990_1786_1_290) (ec12990_1786_1_1284 e)

private theorem ec12990_1786_1_1301 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_334 (ec12990_1786_1_1046 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_334 (ec12990_1786_1_722 e) (ec12990_1786_1_1046 e) (ec12990_1786_1_1287 e)

private theorem ec12990_1786_1_1302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (ec12990_1786_1_722 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 ec12990_1786_1_334) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e ec12990_1786_1_334 (ec12990_1786_1_722 e) (ec12990_1786_1_1046 e) (ec12990_1786_1_1287 e)

private theorem ec12990_1786_1_1303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_722 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 ec12990_1786_1_334) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1106 e ec12990_1786_1_334 (ec12990_1786_1_722 e) (ec12990_1786_1_1046 e) (ec12990_1786_1_1287 e)

private theorem ec12990_1786_1_1304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_348 e) ec12990_1786_1_756 → @LE.le Real Real.instLE (ec12990_1786_1_117 e) (ec12990_1786_1_348 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_739 ec12990_1786_1_756) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1160 e (ec12990_1786_1_117 e) (ec12990_1786_1_348 e) ec12990_1786_1_739 ec12990_1786_1_756 (ec12990_1786_1_1288 e)

private theorem ec12990_1786_1_1305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_327 (ec12990_1786_1_1041 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_327 (ec12990_1786_1_364 e) (ec12990_1786_1_1041 e) (ec12990_1786_1_1292 e)

private theorem ec12990_1786_1_1306 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_364 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_327) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_327 (ec12990_1786_1_364 e) (ec12990_1786_1_1041 e) (ec12990_1786_1_1292 e)

private theorem ec12990_1786_1_1307 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_364 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_327) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_327 (ec12990_1786_1_364 e) (ec12990_1786_1_1041 e) (ec12990_1786_1_1292 e)

private theorem ec12990_1786_1_1308 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) ec12990_1786_1_278 ec12990_1786_1_497 → @LE.le Real Real.instLE ec12990_1786_1_74 ec12990_1786_1_278 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_659 ec12990_1786_1_497) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1113 e ec12990_1786_1_74 ec12990_1786_1_278 ec12990_1786_1_659 ec12990_1786_1_497 (ec12990_1786_1_1297 e)

private theorem ec12990_1786_1_1309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_593 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_415) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_415 (ec12990_1786_1_593 e) (ec12990_1786_1_1097 e) (ec12990_1786_1_1290 e)

private theorem ec12990_1786_1_1310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (ec12990_1786_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_415) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_415 (ec12990_1786_1_593 e) (ec12990_1786_1_1097 e) (ec12990_1786_1_1290 e)

private theorem ec12990_1786_1_1311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_415 (ec12990_1786_1_1097 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_415 (ec12990_1786_1_593 e) (ec12990_1786_1_1097 e) (ec12990_1786_1_1290 e)

private theorem ec12990_1786_1_1312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_722 e) ec12990_1786_1_652 → @LT.lt Real Real.instLT (ec12990_1786_1_364 e) (ec12990_1786_1_722 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_621 ec12990_1786_1_652) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1125 e (ec12990_1786_1_364 e) (ec12990_1786_1_722 e) ec12990_1786_1_621 ec12990_1786_1_652 (ec12990_1786_1_1307 e)

private theorem ec12990_1786_1_1313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (ec12990_1786_1_705 e) ec12990_1786_1_872 → @Eq Real (ec12990_1786_1_722 e) (ec12990_1786_1_705 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_638 ec12990_1786_1_872) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1110 e (ec12990_1786_1_722 e) (ec12990_1786_1_705 e) ec12990_1786_1_638 ec12990_1786_1_872 (ec12990_1786_1_1303 e)

private theorem ec12990_1786_1_1314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_321 (ec12990_1786_1_1035 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_321 ec12990_1786_1_36 (ec12990_1786_1_1035 e) (ec12990_1786_1_1301 e)

private theorem ec12990_1786_1_1315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 ec12990_1786_1_321) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1106 e ec12990_1786_1_321 ec12990_1786_1_36 (ec12990_1786_1_1035 e) (ec12990_1786_1_1301 e)

private theorem ec12990_1786_1_1316 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) ec12990_1786_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 ec12990_1786_1_321) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e ec12990_1786_1_321 ec12990_1786_1_36 (ec12990_1786_1_1035 e) (ec12990_1786_1_1301 e)

private theorem ec12990_1786_1_1317 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_309 (ec12990_1786_1_1032 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_309 (ec12990_1786_1_281 e) (ec12990_1786_1_1032 e) (ec12990_1786_1_1305 e)

private theorem ec12990_1786_1_1318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_309) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_309 (ec12990_1786_1_281 e) (ec12990_1786_1_1032 e) (ec12990_1786_1_1305 e)

private theorem ec12990_1786_1_1319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_281 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_309) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_309 (ec12990_1786_1_281 e) (ec12990_1786_1_1032 e) (ec12990_1786_1_1305 e)

private theorem ec12990_1786_1_1320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1045 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_281 e) ec12990_1786_1_104) (Nat.add ec12990_1786_1_387 ec12990_1786_1_340) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1054 e (ec12990_1786_1_281 e) ec12990_1786_1_104 ec12990_1786_1_387 ec12990_1786_1_340 (ec12990_1786_1_1187 e) (ec12990_1786_1_1235 e)

private theorem ec12990_1786_1_1321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec12990_1786_1_121 (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_336 ec12990_1786_1_387) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1243 e (ec12990_1786_1_1187 e)

private theorem ec12990_1786_1_1322 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_364 e) (ec12990_1786_1_341 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_682 ec12990_1786_1_393) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1258 e (ec12990_1786_1_1048 e ec12990_1786_1_195 (ec12990_1786_1_364 e) (ec12990_1786_1_849 e) (ec12990_1786_1_1181 e))

private theorem ec12990_1786_1_1323 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_374 e) (ec12990_1786_1_346 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_685 ec12990_1786_1_893) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1193 e (ec12990_1786_1_1222 e)

private theorem ec12990_1786_1_1324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_682 ec12990_1786_1_393) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1322 e (ec12990_1786_1_844 e ec_h0)

private theorem ec12990_1786_1_1325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (Nat.add (Nat.add ec12990_1786_1_1015 ec12990_1786_1_1061) (Nat.mul (Nat.succ n) (Nat.add (ec12990_1786_1_317 ec12990_1786_1_290) (Nat.add ec12990_1786_1_416 ec12990_1786_1_382))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (Nat.add ec12990_1786_1_1015 ec12990_1786_1_1061) Bool.true → @LT.lt Real Real.instLT (ec12990_1786_1_326 e) (ec12990_1786_1_653 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1300 e (ec12990_1786_1_1047 e ec12990_1786_1_290 (ec12990_1786_1_653 e) (ec12990_1786_1_1007 e) (ec12990_1786_1_1165 e))

private theorem ec12990_1786_1_1326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (Nat.add (Nat.add ec12990_1786_1_1015 ec12990_1786_1_1061) (Nat.mul (Nat.succ (nat_lit 65535999)) (Nat.add (ec12990_1786_1_317 ec12990_1786_1_290) (Nat.add ec12990_1786_1_416 ec12990_1786_1_382))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (Nat.add ec12990_1786_1_1015 ec12990_1786_1_1061) Bool.true → @LT.lt Real Real.instLT (ec12990_1786_1_326 e) (ec12990_1786_1_653 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1325 e (nat_lit 65535999)

private theorem ec12990_1786_1_1327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894855680) ec12990_1786_1_314 (ec12990_1786_1_1038 e)) (Nat.add ec12990_1786_1_1015 ec12990_1786_1_1061) Bool.true → @LT.lt Real Real.instLT (ec12990_1786_1_326 e) (ec12990_1786_1_653 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1326 e ((by decide +kernel))

private theorem ec12990_1786_1_1328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_685 ec12990_1786_1_893) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1323 e (ec12990_1786_1_955 e ec_h0)

private theorem ec12990_1786_1_1329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) ec12990_1786_1_288 ec12990_1786_1_567 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_593 e) ec12990_1786_1_288) (Nat.add ec12990_1786_1_736 ec12990_1786_1_567) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1159 e (ec12990_1786_1_593 e) ec12990_1786_1_288 ec12990_1786_1_736 ec12990_1786_1_567 (ec12990_1786_1_1310 e)

private theorem ec12990_1786_1_1330 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_571 e) ec12990_1786_1_912 → @LE.le Real Real.instLE (ec12990_1786_1_593 e) (ec12990_1786_1_571 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_734 ec12990_1786_1_912) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1160 e (ec12990_1786_1_593 e) (ec12990_1786_1_571 e) ec12990_1786_1_734 ec12990_1786_1_912 (ec12990_1786_1_1309 e)

private theorem ec12990_1786_1_1331 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_1786_1_36) (Nat.mul (nat_lit 2) ec12990_1786_1_628) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1112 e ec12990_1786_1_36 ec12990_1786_1_628 (nat_lit 2) (ec12990_1786_1_1316 e)

private theorem ec12990_1786_1_1332 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_788) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1053 e ec12990_1786_1_788 Bool.false (nat_lit 65535999) (ec12990_1786_1_1324 e ec_h0)

private theorem ec12990_1786_1_1333 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) ec12990_1786_1_270 ec12990_1786_1_486 → @Eq Real ec12990_1786_1_36 ec12990_1786_1_270 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_625 ec12990_1786_1_486) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1110 e ec12990_1786_1_36 ec12990_1786_1_270 ec12990_1786_1_625 ec12990_1786_1_486 (ec12990_1786_1_1315 e)

private theorem ec12990_1786_1_1334 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) ec12990_1786_1_104 ec12990_1786_1_444 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_281 e) ec12990_1786_1_104) (Nat.add ec12990_1786_1_608 ec12990_1786_1_444) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1130 e (ec12990_1786_1_281 e) ec12990_1786_1_104 ec12990_1786_1_608 ec12990_1786_1_444 (ec12990_1786_1_1318 e)

private theorem ec12990_1786_1_1335 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_306 e) ec12990_1786_1_597 → @Eq Real (ec12990_1786_1_306 e) (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_614 ec12990_1786_1_597) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1131 e (ec12990_1786_1_281 e) (ec12990_1786_1_306 e) ec12990_1786_1_614 ec12990_1786_1_597 (ec12990_1786_1_1319 e)

private theorem ec12990_1786_1_1336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_303 e) (ec12990_1786_1_157 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_367 ec12990_1786_1_339) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1230 e (ec12990_1786_1_1211 e)

private theorem ec12990_1786_1_1337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_367 ec12990_1786_1_339) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1336 e (ec12990_1786_1_243 e)

private theorem ec12990_1786_1_1338 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (ec12990_1786_1_47 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 ec12990_1786_1_316) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e ec12990_1786_1_316 (ec12990_1786_1_47 e) (ec12990_1786_1_1029 e) (ec12990_1786_1_1314 e)

private theorem ec12990_1786_1_1339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_316 (ec12990_1786_1_1029 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_316 (ec12990_1786_1_47 e) (ec12990_1786_1_1029 e) (ec12990_1786_1_1314 e)

private theorem ec12990_1786_1_1340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_47 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 ec12990_1786_1_316) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1106 e ec12990_1786_1_316 (ec12990_1786_1_47 e) (ec12990_1786_1_1029 e) (ec12990_1786_1_1314 e)

private theorem ec12990_1786_1_1341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec12990_1786_1_78 ec12990_1786_1_35) (Nat.add ec12990_1786_1_753 ec12990_1786_1_752) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1266 e (ec12990_1786_1_1151 e ec12990_1786_1_475 ec12990_1786_1_35 (ec12990_1786_1_1139 e) (ec12990_1786_1_1176 e))

private theorem ec12990_1786_1_1342 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_306 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_302) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_302 (ec12990_1786_1_306 e) (ec12990_1786_1_1020 e) (ec12990_1786_1_1317 e)

private theorem ec12990_1786_1_1343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_306 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_302) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_302 (ec12990_1786_1_306 e) (ec12990_1786_1_1020 e) (ec12990_1786_1_1317 e)

private theorem ec12990_1786_1_1344 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_302 (ec12990_1786_1_1020 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_302 (ec12990_1786_1_306 e) (ec12990_1786_1_1020 e) (ec12990_1786_1_1317 e)

private theorem ec12990_1786_1_1345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (ec12990_1786_1_300 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_406) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_406 (ec12990_1786_1_300 e) (ec12990_1786_1_1095 e) (ec12990_1786_1_1311 e)

private theorem ec12990_1786_1_1346 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_406 (ec12990_1786_1_1095 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_406 (ec12990_1786_1_300 e) (ec12990_1786_1_1095 e) (ec12990_1786_1_1311 e)

private theorem ec12990_1786_1_1347 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_300 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_406) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_406 (ec12990_1786_1_300 e) (ec12990_1786_1_1095 e) (ec12990_1786_1_1311 e)

private theorem ec12990_1786_1_1348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_348 e) (ec12990_1786_1_374 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_662 ec12990_1786_1_683) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1265 e (ec12990_1786_1_1107 e ec12990_1786_1_398 (ec12990_1786_1_374 e) (ec12990_1786_1_1088 e) (ec12990_1786_1_1179 e))

private theorem ec12990_1786_1_1349 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_662 ec12990_1786_1_683) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1348 e (ec12990_1786_1_669 e)

private theorem ec12990_1786_1_1350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec12990_1786_1_280 ec12990_1786_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_380 ec12990_1786_1_335) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1216 e (ec12990_1786_1_1233 e)

private theorem ec12990_1786_1_1351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_380 ec12990_1786_1_335) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1350 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec12990_1786_1_1352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec12990_1786_1_581) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1053 e ec12990_1786_1_581 Bool.false (nat_lit 65535) (ec12990_1786_1_1337 e)

private theorem ec12990_1786_1_1353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec12990_1786_1_958) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1109 e ec12990_1786_1_958 Bool.false (nat_lit 32767999) (ec12990_1786_1_1328 e ec_h0)

private theorem ec12990_1786_1_1354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_733 ec12990_1786_1_703) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1221 e (ec12990_1786_1_1236 e ec_h0)

private theorem ec12990_1786_1_1355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) ec12990_1786_1_35 ec12990_1786_1_648 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec12990_1786_1_78 ec12990_1786_1_35) (Nat.add ec12990_1786_1_635 ec12990_1786_1_648) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1116 e ec12990_1786_1_78 ec12990_1786_1_35 ec12990_1786_1_635 ec12990_1786_1_648 (ec12990_1786_1_1331 e)

private theorem ec12990_1786_1_1356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.mul (Nat.succ (nat_lit 1966079)) ec12990_1786_1_590) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1053 e ec12990_1786_1_590 Bool.true (nat_lit 1966079) (ec12990_1786_1_1351 e)

private theorem ec12990_1786_1_1357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_297 e) (ec12990_1786_1_152 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_693 ec12990_1786_1_627) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1131 e (ec12990_1786_1_152 e) (ec12990_1786_1_297 e) ec12990_1786_1_693 ec12990_1786_1_627 (ec12990_1786_1_1133 e (ec12990_1786_1_112 e) ec12990_1786_1_680 (nat_lit 10) (ec12990_1786_1_1121 e ec12990_1786_1_408 (ec12990_1786_1_112 e) (ec12990_1786_1_1099 e) (ec12990_1786_1_1119 e))) (ec12990_1786_1_1291 e)

private theorem ec12990_1786_1_1358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_693 ec12990_1786_1_627) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1357 e (ec12990_1786_1_242 e)

private theorem ec12990_1786_1_1359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_117 e) (ec12990_1786_1_348 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_739 ec12990_1786_1_756) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1304 e (ec12990_1786_1_1151 e ec12990_1786_1_487 (ec12990_1786_1_348 e) (ec12990_1786_1_1140 e) (ec12990_1786_1_1149 e))

private theorem ec12990_1786_1_1360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) ec12990_1786_1_908 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_594 ec12990_1786_1_908) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1052 e ec12990_1786_1_594 ec12990_1786_1_908 Bool.false Bool.false (ec12990_1786_1_1352 e)

private theorem ec12990_1786_1_1361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) ec12990_1786_1_277 ec12990_1786_1_504 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_47 e) ec12990_1786_1_277) (Nat.add ec12990_1786_1_619 ec12990_1786_1_504) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1116 e (ec12990_1786_1_47 e) ec12990_1786_1_277 ec12990_1786_1_619 ec12990_1786_1_504 (ec12990_1786_1_1338 e)

private theorem ec12990_1786_1_1362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_739 ec12990_1786_1_756) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1359 e (ec12990_1786_1_978 e ec_h0)

private theorem ec12990_1786_1_1363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_112 e) ec12990_1786_1_684 → @LE.le Real Real.instLE (ec12990_1786_1_306 e) (ec12990_1786_1_112 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_596 ec12990_1786_1_684) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1129 e (ec12990_1786_1_306 e) (ec12990_1786_1_112 e) ec12990_1786_1_596 ec12990_1786_1_684 (ec12990_1786_1_1342 e)

private theorem ec12990_1786_1_1364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec12990_1786_1_884) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1109 e ec12990_1786_1_884 Bool.false (nat_lit 32767999) (ec12990_1786_1_1349 e)

private theorem ec12990_1786_1_1365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) ec12990_1786_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 ec12990_1786_1_298) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e ec12990_1786_1_298 ec12990_1786_1_34 (ec12990_1786_1_1022 e) (ec12990_1786_1_1339 e)

private theorem ec12990_1786_1_1366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_298 (ec12990_1786_1_1022 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_298 ec12990_1786_1_34 (ec12990_1786_1_1022 e) (ec12990_1786_1_1339 e)

private theorem ec12990_1786_1_1367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_34) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 ec12990_1786_1_298) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1106 e ec12990_1786_1_298 ec12990_1786_1_34 (ec12990_1786_1_1022 e) (ec12990_1786_1_1339 e)

private theorem ec12990_1786_1_1368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) ec12990_1786_1_760 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_607 ec12990_1786_1_760) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1052 e ec12990_1786_1_607 ec12990_1786_1_760 Bool.true Bool.true (ec12990_1786_1_1356 e)

private theorem ec12990_1786_1_1369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_28 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_284) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_284 (ec12990_1786_1_28 e) (ec12990_1786_1_1016 e) (ec12990_1786_1_1344 e)

private theorem ec12990_1786_1_1370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_28 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_284) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_284 (ec12990_1786_1_28 e) (ec12990_1786_1_1016 e) (ec12990_1786_1_1344 e)

private theorem ec12990_1786_1_1371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_284 (ec12990_1786_1_1016 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_284 (ec12990_1786_1_28 e) (ec12990_1786_1_1016 e) (ec12990_1786_1_1344 e)

private theorem ec12990_1786_1_1372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_213 e) ec12990_1786_1_899 → @Eq Real (ec12990_1786_1_300 e) (ec12990_1786_1_213 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_729 ec12990_1786_1_899) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1156 e (ec12990_1786_1_300 e) (ec12990_1786_1_213 e) ec12990_1786_1_729 ec12990_1786_1_899 (ec12990_1786_1_1347 e)

private theorem ec12990_1786_1_1373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) ec12990_1786_1_1012 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_962 ec12990_1786_1_1012) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1108 e ec12990_1786_1_962 ec12990_1786_1_1012 Bool.false Bool.false (ec12990_1786_1_1353 e ec_h0)

private theorem ec12990_1786_1_1374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_868) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1132 e ec12990_1786_1_868 Bool.false (nat_lit 65535999) (ec12990_1786_1_1358 e)

private theorem ec12990_1786_1_1375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) ec12990_1786_1_254 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_396) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_396 ec12990_1786_1_254 (ec12990_1786_1_1090 e) (ec12990_1786_1_1346 e)

private theorem ec12990_1786_1_1376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_254) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_396) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_396 ec12990_1786_1_254 (ec12990_1786_1_1090 e) (ec12990_1786_1_1346 e)

private theorem ec12990_1786_1_1377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_396 (ec12990_1786_1_1090 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_396 ec12990_1786_1_254 (ec12990_1786_1_1090 e) (ec12990_1786_1_1346 e)

private theorem ec12990_1786_1_1378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec12990_1786_1_28 e))) (Nat.mul (nat_lit 8) ec12990_1786_1_586) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1133 e (ec12990_1786_1_28 e) ec12990_1786_1_586 (nat_lit 8) (ec12990_1786_1_1370 e)

private theorem ec12990_1786_1_1379 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_1786_1_28 e)) (Nat.mul (nat_lit 2) ec12990_1786_1_585) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1128 e (ec12990_1786_1_28 e) ec12990_1786_1_585 (nat_lit 2) (ec12990_1786_1_1369 e)

private theorem ec12990_1786_1_1380 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) ec12990_1786_1_172 ec12990_1786_1_855 → @Eq Real ec12990_1786_1_34 ec12990_1786_1_172 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_611 ec12990_1786_1_855) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1110 e ec12990_1786_1_34 ec12990_1786_1_172 ec12990_1786_1_611 ec12990_1786_1_855 (ec12990_1786_1_1367 e)

private theorem ec12990_1786_1_1381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) ec12990_1786_1_800 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_886 ec12990_1786_1_800) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1108 e ec12990_1786_1_886 ec12990_1786_1_800 Bool.false Bool.false (ec12990_1786_1_1364 e)

private theorem ec12990_1786_1_1382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec12990_1786_1_923) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1161 e ec12990_1786_1_923 Bool.false (nat_lit 32767999) (ec12990_1786_1_1362 e ec_h0)

private theorem ec12990_1786_1_1383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_297 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 ec12990_1786_1_285) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1106 e ec12990_1786_1_285 (ec12990_1786_1_297 e) (ec12990_1786_1_1014 e) (ec12990_1786_1_1366 e)

private theorem ec12990_1786_1_1384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_285 (ec12990_1786_1_1014 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_285 (ec12990_1786_1_297 e) (ec12990_1786_1_1014 e) (ec12990_1786_1_1366 e)

private theorem ec12990_1786_1_1385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (ec12990_1786_1_297 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 ec12990_1786_1_285) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e ec12990_1786_1_285 (ec12990_1786_1_297 e) (ec12990_1786_1_1014 e) (ec12990_1786_1_1366 e)

private theorem ec12990_1786_1_1386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_584 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_272) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_272 (ec12990_1786_1_584 e) (ec12990_1786_1_995 e) (ec12990_1786_1_1371 e)

private theorem ec12990_1786_1_1387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_584 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_272) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_272 (ec12990_1786_1_584 e) (ec12990_1786_1_995 e) (ec12990_1786_1_1371 e)

private theorem ec12990_1786_1_1388 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_272 (ec12990_1786_1_995 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_272 (ec12990_1786_1_584 e) (ec12990_1786_1_995 e) (ec12990_1786_1_1371 e)

private theorem ec12990_1786_1_1389 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_986 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_876 ec12990_1786_1_986) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1126 e ec12990_1786_1_876 ec12990_1786_1_986 Bool.false Bool.false (ec12990_1786_1_1374 e)

private theorem ec12990_1786_1_1390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_155 e) (ec12990_1786_1_653 e)) (Nat.add ec12990_1786_1_655 ec12990_1786_1_675) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1283 e (ec12990_1786_1_1206 e)

private theorem ec12990_1786_1_1391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) ec12990_1786_1_109 ec12990_1786_1_527 → @Eq Real ec12990_1786_1_254 ec12990_1786_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_726 ec12990_1786_1_527) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1156 e ec12990_1786_1_254 ec12990_1786_1_109 ec12990_1786_1_726 ec12990_1786_1_527 (ec12990_1786_1_1376 e)

private theorem ec12990_1786_1_1392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_647 e) ec12990_1786_1_651 → @LT.lt Real Real.instLT (ec12990_1786_1_52 e) (ec12990_1786_1_647 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_605 ec12990_1786_1_651) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1125 e (ec12990_1786_1_52 e) (ec12990_1786_1_647 e) ec12990_1786_1_605 ec12990_1786_1_651 (ec12990_1786_1_1378 e)

private theorem ec12990_1786_1_1393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_47 e)) ec12990_1786_1_618 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_297 e) (ec12990_1786_1_47 e))) (Nat.add ec12990_1786_1_603 ec12990_1786_1_618) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec12990_1786_1_1104 e) (ec12990_1786_1_297 e) (ec12990_1786_1_47 e) ec12990_1786_1_603 ec12990_1786_1_618 (ec12990_1786_1_1383 e)

private theorem ec12990_1786_1_1394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_1786_1_584 e))) (Nat.mul (nat_lit 2) ec12990_1786_1_577) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1133 e (ec12990_1786_1_584 e) ec12990_1786_1_577 (nat_lit 2) (ec12990_1786_1_1387 e)

private theorem ec12990_1786_1_1395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_484 e) ec12990_1786_1_511 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_584 e) (ec12990_1786_1_484 e)) (Nat.add ec12990_1786_1_579 ec12990_1786_1_511) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1130 e (ec12990_1786_1_584 e) (ec12990_1786_1_484 e) ec12990_1786_1_579 ec12990_1786_1_511 (ec12990_1786_1_1386 e)

private theorem ec12990_1786_1_1396 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_266 (ec12990_1786_1_1000 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_266 (ec12990_1786_1_364 e) (ec12990_1786_1_1000 e) (ec12990_1786_1_1384 e)

private theorem ec12990_1786_1_1397 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (ec12990_1786_1_364 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 ec12990_1786_1_266) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e ec12990_1786_1_266 (ec12990_1786_1_364 e) (ec12990_1786_1_1000 e) (ec12990_1786_1_1384 e)

private theorem ec12990_1786_1_1398 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_364 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 ec12990_1786_1_266) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1106 e ec12990_1786_1_266 (ec12990_1786_1_364 e) (ec12990_1786_1_1000 e) (ec12990_1786_1_1384 e)

private theorem ec12990_1786_1_1399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_254) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_256) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_256 ec12990_1786_1_254 (ec12990_1786_1_985 e) (ec12990_1786_1_1388 e)

private theorem ec12990_1786_1_1400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_256 (ec12990_1786_1_985 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_256 ec12990_1786_1_254 (ec12990_1786_1_985 e) (ec12990_1786_1_1388 e)

private theorem ec12990_1786_1_1401 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) ec12990_1786_1_254 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_256) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_256 ec12990_1786_1_254 (ec12990_1786_1_985 e) (ec12990_1786_1_1388 e)

private theorem ec12990_1786_1_1402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_306 e) (ec12990_1786_1_112 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_596 ec12990_1786_1_684) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1363 e (ec12990_1786_1_1120 e ec12990_1786_1_408 (ec12990_1786_1_112 e) (ec12990_1786_1_1099 e) (ec12990_1786_1_1119 e))

private theorem ec12990_1786_1_1403 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_596 ec12990_1786_1_684) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1402 e (ec12990_1786_1_526 e ec_h0)

private theorem ec12990_1786_1_1404 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_947 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_928 ec12990_1786_1_947) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1155 e ec12990_1786_1_928 ec12990_1786_1_947 Bool.false Bool.false (ec12990_1786_1_1382 e ec_h0)

private theorem ec12990_1786_1_1405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_386 (ec12990_1786_1_1083 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_386 (ec12990_1786_1_323 e) (ec12990_1786_1_1083 e) (ec12990_1786_1_1377 e)

private theorem ec12990_1786_1_1406 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_323 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_386) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_386 (ec12990_1786_1_323 e) (ec12990_1786_1_1083 e) (ec12990_1786_1_1377 e)

private theorem ec12990_1786_1_1407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (ec12990_1786_1_323 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_386) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_386 (ec12990_1786_1_323 e) (ec12990_1786_1_1083 e) (ec12990_1786_1_1377 e)

private theorem ec12990_1786_1_1408 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_722 e) (ec12990_1786_1_705 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_658 ec12990_1786_1_877) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1239 e (ec12990_1786_1_1282 e)

private theorem ec12990_1786_1_1409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) ec12990_1786_1_109 ec12990_1786_1_442 → @Eq Real ec12990_1786_1_254 ec12990_1786_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_565 ec12990_1786_1_442) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1127 e ec12990_1786_1_254 ec12990_1786_1_109 ec12990_1786_1_565 ec12990_1786_1_442 (ec12990_1786_1_1399 e)

private theorem ec12990_1786_1_1410 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (ec12990_1786_1_722 e) ec12990_1786_1_636 → @LT.lt Real Real.instLT (ec12990_1786_1_364 e) (ec12990_1786_1_722 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_592 ec12990_1786_1_636) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1114 e (ec12990_1786_1_364 e) (ec12990_1786_1_722 e) ec12990_1786_1_592 ec12990_1786_1_636 (ec12990_1786_1_1398 e)

private theorem ec12990_1786_1_1411 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (ec12990_1786_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 ec12990_1786_1_248) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e ec12990_1786_1_248 (ec12990_1786_1_281 e) (ec12990_1786_1_990 e) (ec12990_1786_1_1396 e)

private theorem ec12990_1786_1_1412 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_248 (ec12990_1786_1_990 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_248 (ec12990_1786_1_281 e) (ec12990_1786_1_990 e) (ec12990_1786_1_1396 e)

private theorem ec12990_1786_1_1413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_281 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 ec12990_1786_1_248) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1106 e ec12990_1786_1_248 (ec12990_1786_1_281 e) (ec12990_1786_1_990 e) (ec12990_1786_1_1396 e)

private theorem ec12990_1786_1_1414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_234 (ec12990_1786_1_965 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_234 (ec12990_1786_1_323 e) (ec12990_1786_1_965 e) (ec12990_1786_1_1400 e)

private theorem ec12990_1786_1_1415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_323 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_234) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_234 (ec12990_1786_1_323 e) (ec12990_1786_1_965 e) (ec12990_1786_1_1400 e)

private theorem ec12990_1786_1_1416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_323 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_234) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_234 (ec12990_1786_1_323 e) (ec12990_1786_1_965 e) (ec12990_1786_1_1400 e)

private theorem ec12990_1786_1_1417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 655359999)) ec12990_1786_1_852) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1132 e ec12990_1786_1_852 Bool.false (nat_lit 655359999) (ec12990_1786_1_1403 e ec_h0)

private theorem ec12990_1786_1_1418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_60 e) ec12990_1786_1_575 → @Eq Real (ec12990_1786_1_323 e) (ec12990_1786_1_60 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_713 ec12990_1786_1_575) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1156 e (ec12990_1786_1_323 e) (ec12990_1786_1_60 e) ec12990_1786_1_713 ec12990_1786_1_575 (ec12990_1786_1_1406 e)

private theorem ec12990_1786_1_1419 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) ec12990_1786_1_254 ec12990_1786_1_728 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_323 e) ec12990_1786_1_254) (Nat.add ec12990_1786_1_710 ec12990_1786_1_728) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1159 e (ec12990_1786_1_323 e) ec12990_1786_1_254 ec12990_1786_1_710 ec12990_1786_1_728 (ec12990_1786_1_1407 e)

private theorem ec12990_1786_1_1420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (ec12990_1786_1_501 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_379) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_379 (ec12990_1786_1_501 e) (ec12990_1786_1_1076 e) (ec12990_1786_1_1405 e)

private theorem ec12990_1786_1_1421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_379 (ec12990_1786_1_1076 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_379 (ec12990_1786_1_501 e) (ec12990_1786_1_1076 e) (ec12990_1786_1_1405 e)

private theorem ec12990_1786_1_1422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_501 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_379) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_379 (ec12990_1786_1_501 e) (ec12990_1786_1_1076 e) (ec12990_1786_1_1405 e)

private theorem ec12990_1786_1_1423 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) ec12990_1786_1_104 ec12990_1786_1_461 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_281 e) ec12990_1786_1_104) (Nat.add ec12990_1786_1_578 ec12990_1786_1_461) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1116 e (ec12990_1786_1_281 e) ec12990_1786_1_104 ec12990_1786_1_578 ec12990_1786_1_461 (ec12990_1786_1_1411 e)

private theorem ec12990_1786_1_1424 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (ec12990_1786_1_306 e) ec12990_1786_1_559 → @Eq Real (ec12990_1786_1_306 e) (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_576 ec12990_1786_1_559) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1115 e (ec12990_1786_1_281 e) (ec12990_1786_1_306 e) ec12990_1786_1_576 ec12990_1786_1_559 (ec12990_1786_1_1413 e)

private theorem ec12990_1786_1_1425 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_60 e) ec12990_1786_1_601 → @Eq Real (ec12990_1786_1_323 e) (ec12990_1786_1_60 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_541 ec12990_1786_1_601) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1127 e (ec12990_1786_1_323 e) (ec12990_1786_1_60 e) ec12990_1786_1_541 ec12990_1786_1_601 (ec12990_1786_1_1416 e)

private theorem ec12990_1786_1_1426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) ec12990_1786_1_254 ec12990_1786_1_569 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_323 e) ec12990_1786_1_254) (Nat.add ec12990_1786_1_540 ec12990_1786_1_569) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1130 e (ec12990_1786_1_323 e) ec12990_1786_1_254 ec12990_1786_1_540 ec12990_1786_1_569 (ec12990_1786_1_1415 e)

private theorem ec12990_1786_1_1427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_212 (ec12990_1786_1_913 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_212 (ec12990_1786_1_501 e) (ec12990_1786_1_913 e) (ec12990_1786_1_1414 e)

private theorem ec12990_1786_1_1428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_501 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_212) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_212 (ec12990_1786_1_501 e) (ec12990_1786_1_913 e) (ec12990_1786_1_1414 e)

private theorem ec12990_1786_1_1429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_501 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_212) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_212 (ec12990_1786_1_501 e) (ec12990_1786_1_913 e) (ec12990_1786_1_1414 e)

private theorem ec12990_1786_1_1430 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (ec12990_1786_1_306 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 ec12990_1786_1_233) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e ec12990_1786_1_233 (ec12990_1786_1_306 e) (ec12990_1786_1_973 e) (ec12990_1786_1_1412 e)

private theorem ec12990_1786_1_1431 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_233 (ec12990_1786_1_973 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_233 (ec12990_1786_1_306 e) (ec12990_1786_1_973 e) (ec12990_1786_1_1412 e)

private theorem ec12990_1786_1_1432 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_306 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 ec12990_1786_1_233) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1106 e ec12990_1786_1_233 (ec12990_1786_1_306 e) (ec12990_1786_1_973 e) (ec12990_1786_1_1412 e)

private theorem ec12990_1786_1_1433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1786_1_364 e) (ec12990_1786_1_722 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_621 ec12990_1786_1_652) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1312 e (ec12990_1786_1_1214 e)

private theorem ec12990_1786_1_1434 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_336 ec12990_1786_1_387) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1321 e (ec12990_1786_1_1225 e ec_h0)

private theorem ec12990_1786_1_1435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1786_1_501 e))) (Nat.mul (nat_lit 65536) ec12990_1786_1_532) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1133 e (ec12990_1786_1_501 e) ec12990_1786_1_532 (nat_lit 65536) (ec12990_1786_1_1428 e)

private theorem ec12990_1786_1_1436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_361 ec12990_1786_1_644) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1259 e (ec12990_1786_1_1298 e)

private theorem ec12990_1786_1_1437 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (ec12990_1786_1_112 e) ec12990_1786_1_696 → @LE.le Real Real.instLE (ec12990_1786_1_306 e) (ec12990_1786_1_112 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_564 ec12990_1786_1_696) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1113 e (ec12990_1786_1_306 e) (ec12990_1786_1_112 e) ec12990_1786_1_564 ec12990_1786_1_696 (ec12990_1786_1_1432 e)

private theorem ec12990_1786_1_1438 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1786_1_501 e))) (Nat.mul (nat_lit 65536) ec12990_1786_1_707) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1153 e (ec12990_1786_1_501 e) ec12990_1786_1_707 (nat_lit 65536) (ec12990_1786_1_1422 e)

private theorem ec12990_1786_1_1439 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_269 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_197) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_197 (ec12990_1786_1_269 e) (ec12990_1786_1_874 e) (ec12990_1786_1_1427 e)

private theorem ec12990_1786_1_1440 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_269 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_197) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_197 (ec12990_1786_1_269 e) (ec12990_1786_1_874 e) (ec12990_1786_1_1427 e)

private theorem ec12990_1786_1_1441 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_197 (ec12990_1786_1_874 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_197 (ec12990_1786_1_269 e) (ec12990_1786_1_874 e) (ec12990_1786_1_1427 e)

private theorem ec12990_1786_1_1442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_222 (ec12990_1786_1_961 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_222 (ec12990_1786_1_117 e) (ec12990_1786_1_961 e) (ec12990_1786_1_1431 e)

private theorem ec12990_1786_1_1443 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_117 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 ec12990_1786_1_222) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1106 e ec12990_1786_1_222 (ec12990_1786_1_117 e) (ec12990_1786_1_961 e) (ec12990_1786_1_1431 e)

private theorem ec12990_1786_1_1444 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (ec12990_1786_1_117 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 ec12990_1786_1_222) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e ec12990_1786_1_222 (ec12990_1786_1_117 e) (ec12990_1786_1_961 e) (ec12990_1786_1_1431 e)

private theorem ec12990_1786_1_1445 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_297 e) (ec12990_1786_1_152 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_706 ec12990_1786_1_599) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1115 e (ec12990_1786_1_152 e) (ec12990_1786_1_297 e) ec12990_1786_1_706 ec12990_1786_1_599 (ec12990_1786_1_1111 e (ec12990_1786_1_112 e) ec12990_1786_1_700 (nat_lit 10) (ec12990_1786_1_1106 e ec12990_1786_1_418 (ec12990_1786_1_112 e) (ec12990_1786_1_1098 e) (ec12990_1786_1_1105 e))) (ec12990_1786_1_1385 e)

private theorem ec12990_1786_1_1446 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_117 e) ec12990_1786_1_741 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_501 e) (ec12990_1786_1_117 e)) (Nat.add ec12990_1786_1_708 ec12990_1786_1_741) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1159 e (ec12990_1786_1_501 e) (ec12990_1786_1_117 e) ec12990_1786_1_708 ec12990_1786_1_741 (ec12990_1786_1_1420 e)

private theorem ec12990_1786_1_1447 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_706 ec12990_1786_1_599) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1445 e (ec12990_1786_1_242 e)

private theorem ec12990_1786_1_1448 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.mul (Nat.succ (nat_lit 655359998)) ec12990_1786_1_604) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1053 e ec12990_1786_1_604 Bool.true (nat_lit 655359998) (ec12990_1786_1_1434 e ec_h0)

private theorem ec12990_1786_1_1449 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1786_1_312 e) (ec12990_1786_1_349 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_357 ec12990_1786_1_598) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1237 e (ec12990_1786_1_1320 e)

private theorem ec12990_1786_1_1450 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_484 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_366) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_366 (ec12990_1786_1_484 e) (ec12990_1786_1_1073 e) (ec12990_1786_1_1421 e)

private theorem ec12990_1786_1_1451 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (ec12990_1786_1_484 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_366) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_366 (ec12990_1786_1_484 e) (ec12990_1786_1_1073 e) (ec12990_1786_1_1421 e)

private theorem ec12990_1786_1_1452 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_366 (ec12990_1786_1_1073 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_366 (ec12990_1786_1_484 e) (ec12990_1786_1_1073 e) (ec12990_1786_1_1421 e)

private theorem ec12990_1786_1_1453 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_357 ec12990_1786_1_598) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1449 e (ec12990_1786_1_390 e)

private theorem ec12990_1786_1_1454 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_297 e) (ec12990_1786_1_47 e))) (Nat.add ec12990_1786_1_630 ec12990_1786_1_642) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1299 e (ec12990_1786_1_1275 e)

private theorem ec12990_1786_1_1455 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1786_1_269 e))) (Nat.mul (nat_lit 65536) ec12990_1786_1_520) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1133 e (ec12990_1786_1_269 e) ec12990_1786_1_520 (nat_lit 65536) (ec12990_1786_1_1439 e)

private theorem ec12990_1786_1_1456 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_484 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_165) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_165 (ec12990_1786_1_484 e) (ec12990_1786_1_735 e) (ec12990_1786_1_1441 e)

private theorem ec12990_1786_1_1457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_484 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_165) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_165 (ec12990_1786_1_484 e) (ec12990_1786_1_735 e) (ec12990_1786_1_1441 e)

private theorem ec12990_1786_1_1458 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_165 (ec12990_1786_1_735 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_165 (ec12990_1786_1_484 e) (ec12990_1786_1_735 e) (ec12990_1786_1_1441 e)

private theorem ec12990_1786_1_1459 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_501 e) ec12990_1786_1_531 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_269 e) (ec12990_1786_1_501 e)) (Nat.add ec12990_1786_1_519 ec12990_1786_1_531) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1130 e (ec12990_1786_1_269 e) (ec12990_1786_1_501 e) ec12990_1786_1_519 ec12990_1786_1_531 (ec12990_1786_1_1440 e)

private theorem ec12990_1786_1_1460 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_550 e) ec12990_1786_1_746 → @LT.lt Real Real.instLT (ec12990_1786_1_521 e) (ec12990_1786_1_550 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_547 ec12990_1786_1_746) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1125 e (ec12990_1786_1_521 e) (ec12990_1786_1_550 e) ec12990_1786_1_547 ec12990_1786_1_746 (ec12990_1786_1_1435 e)

private theorem ec12990_1786_1_1461 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (ec12990_1786_1_348 e) ec12990_1786_1_663 → @LE.le Real Real.instLE (ec12990_1786_1_117 e) (ec12990_1786_1_348 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_546 ec12990_1786_1_663) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1113 e (ec12990_1786_1_117 e) (ec12990_1786_1_348 e) ec12990_1786_1_546 ec12990_1786_1_663 (ec12990_1786_1_1443 e)

private theorem ec12990_1786_1_1462 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec12990_1786_1_866) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1109 e ec12990_1786_1_866 Bool.false (nat_lit 32767999) (ec12990_1786_1_1447 e)

private theorem ec12990_1786_1_1463 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_201 (ec12990_1786_1_904 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_201 (ec12990_1786_1_593 e) (ec12990_1786_1_904 e) (ec12990_1786_1_1442 e)

private theorem ec12990_1786_1_1464 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (ec12990_1786_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 ec12990_1786_1_201) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e ec12990_1786_1_201 (ec12990_1786_1_593 e) (ec12990_1786_1_904 e) (ec12990_1786_1_1442 e)

private theorem ec12990_1786_1_1465 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_593 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 ec12990_1786_1_201) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1106 e ec12990_1786_1_201 (ec12990_1786_1_593 e) (ec12990_1786_1_904 e) (ec12990_1786_1_1442 e)

private theorem ec12990_1786_1_1466 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) ec12990_1786_1_927 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_740 ec12990_1786_1_927) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1052 e ec12990_1786_1_740 ec12990_1786_1_927 Bool.true Bool.false (ec12990_1786_1_1453 e)

private theorem ec12990_1786_1_1467 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_550 e) ec12990_1786_1_842 → @LT.lt Real Real.instLT (ec12990_1786_1_521 e) (ec12990_1786_1_550 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_716 ec12990_1786_1_842) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1154 e (ec12990_1786_1_521 e) (ec12990_1786_1_550 e) ec12990_1786_1_716 ec12990_1786_1_842 (ec12990_1786_1_1438 e)

private theorem ec12990_1786_1_1468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) ec12990_1786_1_104 ec12990_1786_1_529 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_484 e) ec12990_1786_1_104) (Nat.add ec12990_1786_1_697 ec12990_1786_1_529) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1159 e (ec12990_1786_1_484 e) ec12990_1786_1_104 ec12990_1786_1_697 ec12990_1786_1_529 (ec12990_1786_1_1451 e)

private theorem ec12990_1786_1_1469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_364 e) ec12990_1786_1_616 → @Eq Real (ec12990_1786_1_364 e) (ec12990_1786_1_341 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_846 ec12990_1786_1_616) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1131 e (ec12990_1786_1_341 e) (ec12990_1786_1_364 e) ec12990_1786_1_846 ec12990_1786_1_616 (ec12990_1786_1_1454 e)

private theorem ec12990_1786_1_1470 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_453 e) ec12990_1786_1_909 → @Eq Real (ec12990_1786_1_484 e) (ec12990_1786_1_453 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_698 ec12990_1786_1_909) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1156 e (ec12990_1786_1_484 e) (ec12990_1786_1_453 e) ec12990_1786_1_698 ec12990_1786_1_909 (ec12990_1786_1_1450 e)

private theorem ec12990_1786_1_1471 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_138 (ec12990_1786_1_610 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_138 (ec12990_1786_1_255 e) (ec12990_1786_1_610 e) (ec12990_1786_1_1458 e)

private theorem ec12990_1786_1_1472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_138) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_138 (ec12990_1786_1_255 e) (ec12990_1786_1_610 e) (ec12990_1786_1_1458 e)

private theorem ec12990_1786_1_1473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_138) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_138 (ec12990_1786_1_255 e) (ec12990_1786_1_610 e) (ec12990_1786_1_1458 e)

private theorem ec12990_1786_1_1474 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_255 e) ec12990_1786_1_104) ec12990_1786_1_738 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1786_1_269 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_255 e) ec12990_1786_1_104) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_537 ec12990_1786_1_738) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1125 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1786_1_269 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_255 e) ec12990_1786_1_104) ec12990_1786_1_537 ec12990_1786_1_738 (ec12990_1786_1_1455 e)

private theorem ec12990_1786_1_1475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) ec12990_1786_1_104 ec12990_1786_1_444 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_484 e) ec12990_1786_1_104) (Nat.add ec12990_1786_1_511 ec12990_1786_1_444) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1130 e (ec12990_1786_1_484 e) ec12990_1786_1_104 ec12990_1786_1_511 ec12990_1786_1_444 (ec12990_1786_1_1456 e)

private theorem ec12990_1786_1_1476 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_453 e) ec12990_1786_1_782 → @Eq Real (ec12990_1786_1_484 e) (ec12990_1786_1_453 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_499 ec12990_1786_1_782) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1127 e (ec12990_1786_1_484 e) (ec12990_1786_1_453 e) ec12990_1786_1_499 ec12990_1786_1_782 (ec12990_1786_1_1457 e)

private theorem ec12990_1786_1_1477 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_174 (ec12990_1786_1_839 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_174 (ec12990_1786_1_300 e) (ec12990_1786_1_839 e) (ec12990_1786_1_1463 e)

private theorem ec12990_1786_1_1478 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (ec12990_1786_1_300 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 ec12990_1786_1_174) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e ec12990_1786_1_174 (ec12990_1786_1_300 e) (ec12990_1786_1_839 e) (ec12990_1786_1_1463 e)

private theorem ec12990_1786_1_1479 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_300 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 ec12990_1786_1_174) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1106 e ec12990_1786_1_174 (ec12990_1786_1_300 e) (ec12990_1786_1_839 e) (ec12990_1786_1_1463 e)

private theorem ec12990_1786_1_1480 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) ec12990_1786_1_288 ec12990_1786_1_498 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_593 e) ec12990_1786_1_288) (Nat.add ec12990_1786_1_535 ec12990_1786_1_498) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1116 e (ec12990_1786_1_593 e) ec12990_1786_1_288 ec12990_1786_1_535 ec12990_1786_1_498 (ec12990_1786_1_1464 e)

private theorem ec12990_1786_1_1481 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_351 (ec12990_1786_1_1070 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_351 (ec12990_1786_1_122 e) (ec12990_1786_1_1070 e) (ec12990_1786_1_1452 e)

private theorem ec12990_1786_1_1482 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (ec12990_1786_1_122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_351) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_351 (ec12990_1786_1_122 e) (ec12990_1786_1_1070 e) (ec12990_1786_1_1452 e)

private theorem ec12990_1786_1_1483 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_122 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_351) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_351 (ec12990_1786_1_122 e) (ec12990_1786_1_1070 e) (ec12990_1786_1_1452 e)

private theorem ec12990_1786_1_1484 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) ec12990_1786_1_840 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_871 ec12990_1786_1_840) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1108 e ec12990_1786_1_871 ec12990_1786_1_840 Bool.false Bool.false (ec12990_1786_1_1462 e)

private theorem ec12990_1786_1_1485 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (ec12990_1786_1_571 e) ec12990_1786_1_768 → @LE.le Real Real.instLE (ec12990_1786_1_593 e) (ec12990_1786_1_571 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_536 ec12990_1786_1_768) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1113 e (ec12990_1786_1_593 e) (ec12990_1786_1_571 e) ec12990_1786_1_536 ec12990_1786_1_768 (ec12990_1786_1_1465 e)

private theorem ec12990_1786_1_1486 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_306 e) (ec12990_1786_1_112 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_564 ec12990_1786_1_696) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1437 e (ec12990_1786_1_1172 e)

private theorem ec12990_1786_1_1487 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_564 ec12990_1786_1_696) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1486 e (ec12990_1786_1_526 e ec_h0)

private theorem ec12990_1786_1_1488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_82 ec12990_1786_1_113 (ec12990_1786_1_493 e) (ec12990_1786_1_1471 e)

private theorem ec12990_1786_1_1489 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) ec12990_1786_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_82 ec12990_1786_1_113 (ec12990_1786_1_493 e) (ec12990_1786_1_1471 e)

private theorem ec12990_1786_1_1490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_82 (ec12990_1786_1_493 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_82 ec12990_1786_1_113 (ec12990_1786_1_493 e) (ec12990_1786_1_1471 e)

private theorem ec12990_1786_1_1491 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec12990_1786_1_255 e))) (Nat.mul (nat_lit 5) ec12990_1786_1_482) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1133 e (ec12990_1786_1_255 e) ec12990_1786_1_482 (nat_lit 5) (ec12990_1786_1_1472 e)

private theorem ec12990_1786_1_1492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) ec12990_1786_1_104 ec12990_1786_1_444 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_255 e) ec12990_1786_1_104) (Nat.add ec12990_1786_1_481 ec12990_1786_1_444) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1130 e (ec12990_1786_1_255 e) ec12990_1786_1_104 ec12990_1786_1_481 ec12990_1786_1_444 (ec12990_1786_1_1473 e)

private theorem ec12990_1786_1_1493 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (ec12990_1786_1_501 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 ec12990_1786_1_132) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e ec12990_1786_1_132 (ec12990_1786_1_501 e) (ec12990_1786_1_672 e) (ec12990_1786_1_1477 e)

private theorem ec12990_1786_1_1494 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_501 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 ec12990_1786_1_132) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1106 e ec12990_1786_1_132 (ec12990_1786_1_501 e) (ec12990_1786_1_672 e) (ec12990_1786_1_1477 e)

private theorem ec12990_1786_1_1495 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_132 (ec12990_1786_1_672 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_132 (ec12990_1786_1_501 e) (ec12990_1786_1_672 e) (ec12990_1786_1_1477 e)

private theorem ec12990_1786_1_1496 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (ec12990_1786_1_213 e) ec12990_1786_1_845 → @Eq Real (ec12990_1786_1_300 e) (ec12990_1786_1_213 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_522 ec12990_1786_1_845) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1110 e (ec12990_1786_1_300 e) (ec12990_1786_1_213 e) ec12990_1786_1_522 ec12990_1786_1_845 (ec12990_1786_1_1479 e)

private theorem ec12990_1786_1_1497 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_1786_1_122 e))) (Nat.mul (nat_lit 1000) ec12990_1786_1_690) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1153 e (ec12990_1786_1_122 e) ec12990_1786_1_690 (nat_lit 1000) (ec12990_1786_1_1483 e)

private theorem ec12990_1786_1_1498 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.mul (Nat.succ (nat_lit 294911999)) ec12990_1786_1_850) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1109 e ec12990_1786_1_850 Bool.false (nat_lit 294911999) (ec12990_1786_1_1487 e ec_h0)

private theorem ec12990_1786_1_1499 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (ec12990_1786_1_303 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_345) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_345 (ec12990_1786_1_303 e) (ec12990_1786_1_1064 e) (ec12990_1786_1_1481 e)

private theorem ec12990_1786_1_1500 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_303 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_345) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_345 (ec12990_1786_1_303 e) (ec12990_1786_1_1064 e) (ec12990_1786_1_1481 e)

private theorem ec12990_1786_1_1501 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_345 (ec12990_1786_1_1064 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_345 (ec12990_1786_1_303 e) (ec12990_1786_1_1064 e) (ec12990_1786_1_1481 e)

private theorem ec12990_1786_1_1502 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_46 (ec12990_1786_1_122 e) (ec12990_1786_1_399 e) (ec12990_1786_1_1490 e)

private theorem ec12990_1786_1_1503 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_46 (ec12990_1786_1_399 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_46 (ec12990_1786_1_122 e) (ec12990_1786_1_399 e) (ec12990_1786_1_1490 e)

private theorem ec12990_1786_1_1504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_122 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_46 (ec12990_1786_1_122 e) (ec12990_1786_1_399 e) (ec12990_1786_1_1490 e)

private theorem ec12990_1786_1_1505 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_47 e) ec12990_1786_1_641 → @LE.le Real Real.instLE ec12990_1786_1_113 (ec12990_1786_1_47 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_471 ec12990_1786_1_641) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1129 e ec12990_1786_1_113 (ec12990_1786_1_47 e) ec12990_1786_1_471 ec12990_1786_1_641 (ec12990_1786_1_1488 e)

private theorem ec12990_1786_1_1506 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_647 e) ec12990_1786_1_651 → @LE.le Real Real.instLE (ec12990_1786_1_265 e) (ec12990_1786_1_647 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_506 ec12990_1786_1_651) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1129 e (ec12990_1786_1_265 e) (ec12990_1786_1_647 e) ec12990_1786_1_506 ec12990_1786_1_651 (ec12990_1786_1_1491 e)

private theorem ec12990_1786_1_1507 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_270) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 ec12990_1786_1_79) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1106 e ec12990_1786_1_79 ec12990_1786_1_270 (ec12990_1786_1_491 e) (ec12990_1786_1_1495 e)

private theorem ec12990_1786_1_1508 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) ec12990_1786_1_270 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 ec12990_1786_1_79) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e ec12990_1786_1_79 ec12990_1786_1_270 (ec12990_1786_1_491 e) (ec12990_1786_1_1495 e)

private theorem ec12990_1786_1_1509 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_79 (ec12990_1786_1_491 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_79 ec12990_1786_1_270 (ec12990_1786_1_491 e) (ec12990_1786_1_1495 e)

private theorem ec12990_1786_1_1510 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (ec12990_1786_1_117 e) ec12990_1786_1_542 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_501 e) (ec12990_1786_1_117 e)) (Nat.add ec12990_1786_1_496 ec12990_1786_1_542) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1116 e (ec12990_1786_1_501 e) (ec12990_1786_1_117 e) ec12990_1786_1_496 ec12990_1786_1_542 (ec12990_1786_1_1493 e)

private theorem ec12990_1786_1_1511 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (ec12990_1786_1_66 e ec12990_1786_1_277) ec12990_1786_1_793 → @LE.le Real Real.instLE (ec12990_1786_1_501 e) (ec12990_1786_1_66 e ec12990_1786_1_277) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_509 ec12990_1786_1_793) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1113 e (ec12990_1786_1_501 e) (ec12990_1786_1_66 e ec12990_1786_1_277) ec12990_1786_1_509 ec12990_1786_1_793 (ec12990_1786_1_1494 e)

private theorem ec12990_1786_1_1512 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_668 ec12990_1786_1_796) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1281 e ec_h0 (ec12990_1786_1_1332 e ec_h0)

private theorem ec12990_1786_1_1513 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1786_1_34 ec12990_1786_1_172 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_747 ec12990_1786_1_929) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1278 e (ec12990_1786_1_1341 e)

private theorem ec12990_1786_1_1514 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_747 ec12990_1786_1_929) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1513 e ec12990_1786_1_189

private theorem ec12990_1786_1_1515 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_303 e) ec12990_1786_1_681 → @Eq Real (ec12990_1786_1_303 e) (ec12990_1786_1_157 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_699 ec12990_1786_1_681) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1157 e (ec12990_1786_1_157 e) (ec12990_1786_1_303 e) ec12990_1786_1_699 ec12990_1786_1_681 (ec12990_1786_1_1497 e)

private theorem ec12990_1786_1_1516 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1786_1_113 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add (nat_lit 0) ec12990_1786_1_473) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1131 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_113 (nat_lit 0) ec12990_1786_1_473 (ec12990_1786_1_1124 e) (ec12990_1786_1_1489 e)

private theorem ec12990_1786_1_1517 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add (nat_lit 0) ec12990_1786_1_473) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1516 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec12990_1786_1_1518 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e) ec12990_1786_1_24 ec12990_1786_1_183 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1122 e ec12990_1786_1_24 (ec12990_1786_1_303 e) ec12990_1786_1_183 (ec12990_1786_1_1503 e)

private theorem ec12990_1786_1_1519 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_303 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 ec12990_1786_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e ec12990_1786_1_24 (ec12990_1786_1_303 e) ec12990_1786_1_183 (ec12990_1786_1_1503 e)

private theorem ec12990_1786_1_1520 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (ec12990_1786_1_303 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 ec12990_1786_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e ec12990_1786_1_24 (ec12990_1786_1_303 e) ec12990_1786_1_183 (ec12990_1786_1_1503 e)

private theorem ec12990_1786_1_1521 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_1786_1_122 e))) (Nat.mul (nat_lit 1000) ec12990_1786_1_464) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1133 e (ec12990_1786_1_122 e) ec12990_1786_1_464 (nat_lit 1000) (ec12990_1786_1_1504 e)

private theorem ec12990_1786_1_1522 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) ec12990_1786_1_980 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_856 ec12990_1786_1_980) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1108 e ec12990_1786_1_856 ec12990_1786_1_980 Bool.false Bool.true (ec12990_1786_1_1498 e ec_h0)

private theorem ec12990_1786_1_1523 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_122 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 ec12990_1786_1_62) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1106 e ec12990_1786_1_62 (ec12990_1786_1_122 e) (ec12990_1786_1_392 e) (ec12990_1786_1_1509 e)

private theorem ec12990_1786_1_1524 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (ec12990_1786_1_122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 ec12990_1786_1_62) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e ec12990_1786_1_62 (ec12990_1786_1_122 e) (ec12990_1786_1_392 e) (ec12990_1786_1_1509 e)

private theorem ec12990_1786_1_1525 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_62 (ec12990_1786_1_392 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_62 (ec12990_1786_1_122 e) (ec12990_1786_1_392 e) (ec12990_1786_1_1509 e)

private theorem ec12990_1786_1_1526 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_1786_1_270) (Nat.mul (nat_lit 2) ec12990_1786_1_486) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1136 e (nat_lit 2) (ec12990_1786_1_1508 e)

private theorem ec12990_1786_1_1527 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec12990_1786_1_270) (Nat.mul (nat_lit 595) ec12990_1786_1_486) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1136 e (nat_lit 595) (ec12990_1786_1_1508 e)

private theorem ec12990_1786_1_1528 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec12990_1786_1_270) (Nat.mul (nat_lit 1) ec12990_1786_1_486) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1136 e (nat_lit 1) (ec12990_1786_1_1508 e)

private theorem ec12990_1786_1_1529 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1786_1_270)) (Nat.mul (nat_lit 100) ec12990_1786_1_485) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1111 e ec12990_1786_1_270 ec12990_1786_1_485 (nat_lit 100) (ec12990_1786_1_1507 e)

private theorem ec12990_1786_1_1530 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1786_1_303 e))) (Nat.mul (nat_lit 65536) ec12990_1786_1_686) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1153 e (ec12990_1786_1_303 e) ec12990_1786_1_686 (nat_lit 65536) (ec12990_1786_1_1500 e)

private theorem ec12990_1786_1_1531 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_320 (ec12990_1786_1_1058 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_320 (ec12990_1786_1_112 e) (ec12990_1786_1_1058 e) (ec12990_1786_1_1501 e)

private theorem ec12990_1786_1_1532 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_112 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_320) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_320 (ec12990_1786_1_112 e) (ec12990_1786_1_1058 e) (ec12990_1786_1_1501 e)

private theorem ec12990_1786_1_1533 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (ec12990_1786_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_320) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_320 (ec12990_1786_1_112 e) (ec12990_1786_1_1058 e) (ec12990_1786_1_1501 e)

private theorem ec12990_1786_1_1534 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1786_1_52 e) (ec12990_1786_1_647 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_605 ec12990_1786_1_651) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1392 e (ec12990_1786_1_1250 e)

private theorem ec12990_1786_1_1535 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec12990_1786_1_78 ec12990_1786_1_35) (Nat.add ec12990_1786_1_635 ec12990_1786_1_648) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1355 e (ec12990_1786_1_1285 e)

private theorem ec12990_1786_1_1536 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec12990_1786_1_28 e))) (Nat.mul (nat_lit 4) ec12990_1786_1_562) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (Nat.add (Nat.add ec12990_1786_1_1169 ec12990_1786_1_1171) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec12990_1786_1_562) ec12990_1786_1_697)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (Nat.add ec12990_1786_1_1169 ec12990_1786_1_1171) s → @LE.le Real Real.instLE (ec12990_1786_1_484 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec12990_1786_1_28 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) (Nat.add ec12990_1786_1_1169 ec12990_1786_1_1171) (ec12990_1786_1_484 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec12990_1786_1_28 e)) ec12990_1786_1_697 (Nat.mul (nat_lit 4) ec12990_1786_1_562) (ec12990_1786_1_1451 e)

private theorem ec12990_1786_1_1537 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_419 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1121 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032710798190703894930080)) (ec12990_1786_1_1518 e)

private theorem ec12990_1786_1_1538 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) ec12990_1786_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_419 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1120 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032710798190703894930080)) (ec12990_1786_1_1518 e)

private theorem ec12990_1786_1_1539 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_478) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1132 e ec12990_1786_1_478 Bool.false (nat_lit 65535999) (ec12990_1786_1_1517 e)

private theorem ec12990_1786_1_1540 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_155 e) ec12990_1786_1_34) (Nat.add ec12990_1786_1_655 ec12990_1786_1_613) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1280 e (ec12990_1786_1_1365 e)

private theorem ec12990_1786_1_1541 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1786_1_303 e))) (Nat.mul (nat_lit 65536) ec12990_1786_1_445) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1133 e (ec12990_1786_1_303 e) ec12990_1786_1_445 (nat_lit 65536) (ec12990_1786_1_1519 e)

private theorem ec12990_1786_1_1542 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec12990_1786_1_987) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1161 e ec12990_1786_1_987 Bool.false (nat_lit 32767999) (ec12990_1786_1_1514 e)

private theorem ec12990_1786_1_1543 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_303 e) ec12990_1786_1_437 → @Eq Real (ec12990_1786_1_303 e) (ec12990_1786_1_157 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_472 ec12990_1786_1_437) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1131 e (ec12990_1786_1_157 e) (ec12990_1786_1_303 e) ec12990_1786_1_472 ec12990_1786_1_437 (ec12990_1786_1_1521 e)

private theorem ec12990_1786_1_1544 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) ec12990_1786_1_4 ec12990_1786_1_179 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1103 e ec12990_1786_1_4 (ec12990_1786_1_303 e) ec12990_1786_1_179 (ec12990_1786_1_1525 e)

private theorem ec12990_1786_1_1545 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_303 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 ec12990_1786_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1106 e ec12990_1786_1_4 (ec12990_1786_1_303 e) ec12990_1786_1_179 (ec12990_1786_1_1525 e)

private theorem ec12990_1786_1_1546 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (ec12990_1786_1_303 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 ec12990_1786_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e ec12990_1786_1_4 (ec12990_1786_1_303 e) ec12990_1786_1_179 (ec12990_1786_1_1525 e)

private theorem ec12990_1786_1_1547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_1786_1_122 e))) (Nat.mul (nat_lit 1000) ec12990_1786_1_469) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1111 e (ec12990_1786_1_122 e) ec12990_1786_1_469 (nat_lit 1000) (ec12990_1786_1_1523 e)

private theorem ec12990_1786_1_1548 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) ec12990_1786_1_103 ec12990_1786_1_460 → @LT.lt Real Real.instLT ec12990_1786_1_280 ec12990_1786_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_502 ec12990_1786_1_460) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1114 e ec12990_1786_1_280 ec12990_1786_1_103 ec12990_1786_1_502 ec12990_1786_1_460 (ec12990_1786_1_1529 e)

private theorem ec12990_1786_1_1549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_349 e) ec12990_1786_1_790 → @LT.lt Real Real.instLT (ec12990_1786_1_312 e) (ec12990_1786_1_349 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_689 ec12990_1786_1_790) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1154 e (ec12990_1786_1_312 e) (ec12990_1786_1_349 e) ec12990_1786_1_689 ec12990_1786_1_790 (ec12990_1786_1_1530 e)

private theorem ec12990_1786_1_1550 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec12990_1786_1_65) (Nat.mul (nat_lit 3) ec12990_1786_1_432) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1137 e (nat_lit 3) (ec12990_1786_1_1538 e)

private theorem ec12990_1786_1_1551 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_1786_1_65)) (Nat.mul (nat_lit 18446744073709551616) ec12990_1786_1_425) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1133 e ec12990_1786_1_65 ec12990_1786_1_425 (nat_lit 18446744073709551616) (ec12990_1786_1_1537 e)

private theorem ec12990_1786_1_1552 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_1786_1_65) (Nat.mul (nat_lit 1048576) ec12990_1786_1_432) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1137 e (nat_lit 1048576) (ec12990_1786_1_1538 e)

private theorem ec12990_1786_1_1553 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_1786_1_112 e))) (Nat.mul (nat_lit 10) ec12990_1786_1_676) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1153 e (ec12990_1786_1_112 e) ec12990_1786_1_676 (nat_lit 10) (ec12990_1786_1_1532 e)

private theorem ec12990_1786_1_1554 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_430 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1106 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21760664679276348857124679680)) (ec12990_1786_1_1544 e)

private theorem ec12990_1786_1_1555 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e)) ec12990_1786_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_430 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1107 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21760664679276348857124679680)) (ec12990_1786_1_1544 e)

private theorem ec12990_1786_1_1556 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_349 e) ec12990_1786_1_772 → @LT.lt Real Real.instLT (ec12990_1786_1_312 e) (ec12990_1786_1_349 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_462 ec12990_1786_1_772) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1125 e (ec12990_1786_1_312 e) (ec12990_1786_1_349 e) ec12990_1786_1_462 ec12990_1786_1_772 (ec12990_1786_1_1541 e)

private theorem ec12990_1786_1_1557 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1786_1_303 e))) (Nat.mul (nat_lit 65536) ec12990_1786_1_456) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1111 e (ec12990_1786_1_303 e) ec12990_1786_1_456 (nat_lit 65536) (ec12990_1786_1_1545 e)

private theorem ec12990_1786_1_1558 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_949 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_516 ec12990_1786_1_949) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1126 e ec12990_1786_1_516 ec12990_1786_1_949 Bool.false Bool.false (ec12990_1786_1_1539 e)

private theorem ec12990_1786_1_1559 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (ec12990_1786_1_303 e) ec12990_1786_1_458 → @Eq Real (ec12990_1786_1_303 e) (ec12990_1786_1_157 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_479 ec12990_1786_1_458) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1115 e (ec12990_1786_1_157 e) (ec12990_1786_1_303 e) ec12990_1786_1_479 ec12990_1786_1_458 (ec12990_1786_1_1547 e)

private theorem ec12990_1786_1_1560 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_273 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_310) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_310 (ec12990_1786_1_273 e) (ec12990_1786_1_1039 e) (ec12990_1786_1_1531 e)

private theorem ec12990_1786_1_1561 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_310 (ec12990_1786_1_1039 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_310 (ec12990_1786_1_273 e) (ec12990_1786_1_1039 e) (ec12990_1786_1_1531 e)

private theorem ec12990_1786_1_1562 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (ec12990_1786_1_273 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_310) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_310 (ec12990_1786_1_273 e) (ec12990_1786_1_1039 e) (ec12990_1786_1_1531 e)

private theorem ec12990_1786_1_1563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_273 e) (ec12990_1786_1_300 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_694 ec12990_1786_1_517) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1110 e (ec12990_1786_1_273 e) (ec12990_1786_1_300 e) ec12990_1786_1_694 ec12990_1786_1_517 (ec12990_1786_1_1106 e ec12990_1786_1_407 (ec12990_1786_1_273 e) (ec12990_1786_1_1096 e) (ec12990_1786_1_1173 e)) (ec12990_1786_1_1478 e)

private theorem ec12990_1786_1_1564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_694 ec12990_1786_1_517) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1563 e (ec12990_1786_1_490 e)

private theorem ec12990_1786_1_1565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add (nat_lit 0) ec12990_1786_1_432) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1125 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 (nat_lit 0) ec12990_1786_1_432 (ec12990_1786_1_1124 e) (ec12990_1786_1_1538 e)

private theorem ec12990_1786_1_1566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add (nat_lit 0) ec12990_1786_1_432) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1565 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec12990_1786_1_1567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (ec12990_1786_1_281 e) ec12990_1786_1_608 → @LT.lt Real Real.instLT ec12990_1786_1_121 (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_441 ec12990_1786_1_608) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1125 e ec12990_1786_1_121 (ec12990_1786_1_281 e) ec12990_1786_1_441 ec12990_1786_1_608 (ec12990_1786_1_1551 e)

private theorem ec12990_1786_1_1568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_1786_1_65) (Nat.mul (nat_lit 70) ec12990_1786_1_440) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1134 e (nat_lit 70) (ec12990_1786_1_1555 e)

private theorem ec12990_1786_1_1569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_1786_1_65) (Nat.mul (nat_lit 1048576) ec12990_1786_1_440) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1134 e (nat_lit 1048576) (ec12990_1786_1_1555 e)

private theorem ec12990_1786_1_1570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_1786_1_65)) (Nat.mul (nat_lit 18446744073709551616) ec12990_1786_1_450) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1111 e ec12990_1786_1_65 ec12990_1786_1_450 (nat_lit 18446744073709551616) (ec12990_1786_1_1554 e)

private theorem ec12990_1786_1_1571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (ec12990_1786_1_349 e) ec12990_1786_1_764 → @LT.lt Real Real.instLT (ec12990_1786_1_312 e) (ec12990_1786_1_349 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_476 ec12990_1786_1_764) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1114 e (ec12990_1786_1_312 e) (ec12990_1786_1_349 e) ec12990_1786_1_476 ec12990_1786_1_764 (ec12990_1786_1_1557 e)

private theorem ec12990_1786_1_1572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_297 e) ec12990_1786_1_612 → @Eq Real (ec12990_1786_1_297 e) (ec12990_1786_1_152 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_687 ec12990_1786_1_612) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1157 e (ec12990_1786_1_152 e) (ec12990_1786_1_297 e) ec12990_1786_1_687 ec12990_1786_1_612 (ec12990_1786_1_1553 e)

private theorem ec12990_1786_1_1573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_112 e) ec12990_1786_1_673 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_273 e) (ec12990_1786_1_112 e)) (Nat.add ec12990_1786_1_666 ec12990_1786_1_673) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1159 e (ec12990_1786_1_273 e) (ec12990_1786_1_112 e) ec12990_1786_1_666 ec12990_1786_1_673 (ec12990_1786_1_1562 e)

private theorem ec12990_1786_1_1574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_300 e) ec12990_1786_1_731 → @Eq Real (ec12990_1786_1_273 e) (ec12990_1786_1_300 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_665 ec12990_1786_1_731) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1156 e (ec12990_1786_1_273 e) (ec12990_1786_1_300 e) ec12990_1786_1_665 ec12990_1786_1_731 (ec12990_1786_1_1560 e)

private theorem ec12990_1786_1_1575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec12990_1786_1_833) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1109 e ec12990_1786_1_833 Bool.false (nat_lit 32767999) (ec12990_1786_1_1564 e)

private theorem ec12990_1786_1_1576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 12089258177699547671253999407)) ec12990_1786_1_438) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1132 e ec12990_1786_1_438 Bool.true (nat_lit 12089258177699547671253999407) (ec12990_1786_1_1566 e)

private theorem ec12990_1786_1_1577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add (nat_lit 0) ec12990_1786_1_440) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1114 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 (nat_lit 0) ec12990_1786_1_440 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_1786_1_1104 e)) (ec12990_1786_1_1555 e)

private theorem ec12990_1786_1_1578 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add (nat_lit 0) ec12990_1786_1_440) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1577 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec12990_1786_1_1579 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_374 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_301) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_301 (ec12990_1786_1_374 e) (ec12990_1786_1_1026 e) (ec12990_1786_1_1561 e)

private theorem ec12990_1786_1_1580 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (ec12990_1786_1_374 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_301) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_301 (ec12990_1786_1_374 e) (ec12990_1786_1_1026 e) (ec12990_1786_1_1561 e)

private theorem ec12990_1786_1_1581 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_301 (ec12990_1786_1_1026 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_301 (ec12990_1786_1_374 e) (ec12990_1786_1_1026 e) (ec12990_1786_1_1561 e)

private theorem ec12990_1786_1_1582 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (ec12990_1786_1_281 e) ec12990_1786_1_578 → @LT.lt Real Real.instLT ec12990_1786_1_121 (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_454 ec12990_1786_1_578) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1114 e ec12990_1786_1_121 (ec12990_1786_1_281 e) ec12990_1786_1_454 ec12990_1786_1_578 (ec12990_1786_1_1570 e)

private theorem ec12990_1786_1_1583 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_306 e) (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_614 ec12990_1786_1_597) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1335 e (ec12990_1786_1_1343 e)

private theorem ec12990_1786_1_1584 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_614 ec12990_1786_1_597) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1583 e (ec12990_1786_1_294 e)

private theorem ec12990_1786_1_1585 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (Nat.add (Nat.add ec12990_1786_1_1141 ec12990_1786_1_1166) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec12990_1786_1_577) ec12990_1786_1_651)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (Nat.add ec12990_1786_1_1141 ec12990_1786_1_1166) s → @LE.le Real Real.instLE (ec12990_1786_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_1786_1_584 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1296 e (ec12990_1786_1_1394 e)

private theorem ec12990_1786_1_1586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (Nat.add (Nat.add ec12990_1786_1_1141 ec12990_1786_1_1166) (Nat.mul (Nat.succ (nat_lit 899)) (Nat.add (Nat.mul (nat_lit 2) ec12990_1786_1_577) ec12990_1786_1_651)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (Nat.add ec12990_1786_1_1141 ec12990_1786_1_1166) s → @LE.le Real Real.instLE (ec12990_1786_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_1786_1_584 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1585 e (nat_lit 899)

private theorem ec12990_1786_1_1587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (Nat.add ec12990_1786_1_1141 ec12990_1786_1_1166) s → @LE.le Real Real.instLE (ec12990_1786_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_1786_1_584 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1586 e ((by decide +kernel))

private theorem ec12990_1786_1_1588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032710798190703894930080) ec12990_1786_1_419 (ec12990_1786_1_1102 e)) (Nat.add ec12990_1786_1_1141 ec12990_1786_1_1166) Bool.true → @LE.le Real Real.instLE (ec12990_1786_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_1786_1_584 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1587 e Bool.true

private theorem ec12990_1786_1_1589 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.mul (Nat.succ (nat_lit 5440166169819087212299191807)) ec12990_1786_1_459) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1109 e ec12990_1786_1_459 Bool.true (nat_lit 5440166169819087212299191807) (ec12990_1786_1_1578 e)

private theorem ec12990_1786_1_1590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 655359999)) ec12990_1786_1_818) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1132 e ec12990_1786_1_818 Bool.false (nat_lit 655359999) (ec12990_1786_1_1584 e)

private theorem ec12990_1786_1_1591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_346 e) ec12990_1786_1_878 → @Eq Real (ec12990_1786_1_374 e) (ec12990_1786_1_346 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_657 ec12990_1786_1_878) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1156 e (ec12990_1786_1_374 e) (ec12990_1786_1_346 e) ec12990_1786_1_657 ec12990_1786_1_878 (ec12990_1786_1_1579 e)

private theorem ec12990_1786_1_1592 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_117 e) (ec12990_1786_1_348 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_546 ec12990_1786_1_663) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1461 e (ec12990_1786_1_1246 e)

private theorem ec12990_1786_1_1593 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_282 (ec12990_1786_1_1003 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_282 (ec12990_1786_1_653 e) (ec12990_1786_1_1003 e) (ec12990_1786_1_1581 e)

private theorem ec12990_1786_1_1594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (ec12990_1786_1_653 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_282) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_282 (ec12990_1786_1_653 e) (ec12990_1786_1_1003 e) (ec12990_1786_1_1581 e)

private theorem ec12990_1786_1_1595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_653 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_282) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_282 (ec12990_1786_1_653 e) (ec12990_1786_1_1003 e) (ec12990_1786_1_1581 e)

private theorem ec12990_1786_1_1596 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_546 ec12990_1786_1_663) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1592 e (ec12990_1786_1_978 e ec_h0)

private theorem ec12990_1786_1_1597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_594 ec12990_1786_1_908) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1360 e (ec12990_1786_1_1354 e ec_h0)

private theorem ec12990_1786_1_1598 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_722 e) (ec12990_1786_1_705 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_638 ec12990_1786_1_872) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1313 e (ec12990_1786_1_1390 e)

private theorem ec12990_1786_1_1599 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_742 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_827 ec12990_1786_1_742) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1126 e ec12990_1786_1_827 ec12990_1786_1_742 Bool.false Bool.false (ec12990_1786_1_1590 e)

private theorem ec12990_1786_1_1600 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_155 e) (ec12990_1786_1_122 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_664 ec12990_1786_1_465) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1192 e (ec12990_1786_1_1502 e)

private theorem ec12990_1786_1_1601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_664 ec12990_1786_1_465) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1600 e (ec12990_1786_1_718 e ec_h0)

private theorem ec12990_1786_1_1602 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1786_1_364 e) (ec12990_1786_1_722 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_592 ec12990_1786_1_636) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1410 e (ec12990_1786_1_1302 e)

private theorem ec12990_1786_1_1603 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec12990_1786_1_828) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1109 e ec12990_1786_1_828 Bool.false (nat_lit 32767999) (ec12990_1786_1_1596 e ec_h0)

private theorem ec12990_1786_1_1604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_271 (ec12990_1786_1_996 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_271 (ec12990_1786_1_155 e) (ec12990_1786_1_996 e) (ec12990_1786_1_1593 e)

private theorem ec12990_1786_1_1605 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (ec12990_1786_1_155 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_271) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_271 (ec12990_1786_1_155 e) (ec12990_1786_1_996 e) (ec12990_1786_1_1593 e)

private theorem ec12990_1786_1_1606 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_155 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_271) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_271 (ec12990_1786_1_155 e) (ec12990_1786_1_996 e) (ec12990_1786_1_1593 e)

private theorem ec12990_1786_1_1607 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_704 e) ec12990_1786_1_869 → @LE.le Real Real.instLE (ec12990_1786_1_653 e) (ec12990_1786_1_704 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_645 ec12990_1786_1_869) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1160 e (ec12990_1786_1_653 e) (ec12990_1786_1_704 e) ec12990_1786_1_645 ec12990_1786_1_869 (ec12990_1786_1_1595 e)

private theorem ec12990_1786_1_1608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_806) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1132 e ec12990_1786_1_806 Bool.false (nat_lit 65535999) (ec12990_1786_1_1601 e ec_h0)

private theorem ec12990_1786_1_1609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_501 e) (ec12990_1786_1_117 e)) (Nat.add ec12990_1786_1_708 ec12990_1786_1_741) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1446 e (ec12990_1786_1_1289 e)

private theorem ec12990_1786_1_1610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_297 e) (ec12990_1786_1_47 e))) (Nat.add ec12990_1786_1_603 ec12990_1786_1_618) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1393 e (ec12990_1786_1_1340 e)

private theorem ec12990_1786_1_1611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) ec12990_1786_1_918 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_836 ec12990_1786_1_918) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1108 e ec12990_1786_1_836 ec12990_1786_1_918 Bool.false Bool.false (ec12990_1786_1_1603 e ec_h0)

private theorem ec12990_1786_1_1612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_122 e) ec12990_1786_1_692 → @LE.le Real Real.instLE (ec12990_1786_1_155 e) (ec12990_1786_1_122 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_640 ec12990_1786_1_692) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1160 e (ec12990_1786_1_155 e) (ec12990_1786_1_122 e) ec12990_1786_1_640 ec12990_1786_1_692 (ec12990_1786_1_1606 e)

private theorem ec12990_1786_1_1613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) ec12990_1786_1_34 ec12990_1786_1_744 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_155 e) ec12990_1786_1_34) (Nat.add ec12990_1786_1_639 ec12990_1786_1_744) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1162 e ec12990_1786_1_34 ec12990_1786_1_639 ec12990_1786_1_744 (ec12990_1786_1_1605 e)

private theorem ec12990_1786_1_1614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_653 e) ec12990_1786_1_650 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_155 e) (ec12990_1786_1_653 e)) (Nat.add ec12990_1786_1_639 ec12990_1786_1_650) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1162 e (ec12990_1786_1_653 e) ec12990_1786_1_639 ec12990_1786_1_650 (ec12990_1786_1_1605 e)

private theorem ec12990_1786_1_1615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (ec12990_1786_1_722 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_246) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_246 (ec12990_1786_1_722 e) (ec12990_1786_1_945 e) (ec12990_1786_1_1604 e)

private theorem ec12990_1786_1_1616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_246 (ec12990_1786_1_945 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_246 (ec12990_1786_1_722 e) (ec12990_1786_1_945 e) (ec12990_1786_1_1604 e)

private theorem ec12990_1786_1_1617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_722 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_246) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_246 (ec12990_1786_1_722 e) (ec12990_1786_1_945 e) (ec12990_1786_1_1604 e)

private theorem ec12990_1786_1_1618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_467 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_812 ec12990_1786_1_467) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1126 e ec12990_1786_1_812 ec12990_1786_1_467 Bool.false Bool.true (ec12990_1786_1_1608 e ec_h0)

private theorem ec12990_1786_1_1619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_265 e) (ec12990_1786_1_647 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_506 ec12990_1786_1_651) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1506 e (ec12990_1786_1_1250 e)

private theorem ec12990_1786_1_1620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_348 e) (ec12990_1786_1_374 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_758 ec12990_1786_1_656) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1156 e (ec12990_1786_1_348 e) (ec12990_1786_1_374 e) ec12990_1786_1_758 ec12990_1786_1_656 (ec12990_1786_1_1148 e ec12990_1786_1_487 (ec12990_1786_1_348 e) (ec12990_1786_1_1140 e) (ec12990_1786_1_1149 e)) (ec12990_1786_1_1580 e)

private theorem ec12990_1786_1_1621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_758 ec12990_1786_1_656) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1620 e (ec12990_1786_1_669 e)

private theorem ec12990_1786_1_1622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (ec12990_1786_1_364 e) ec12990_1786_1_587 → @Eq Real (ec12990_1786_1_364 e) (ec12990_1786_1_341 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_824 ec12990_1786_1_587) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1115 e (ec12990_1786_1_341 e) (ec12990_1786_1_364 e) ec12990_1786_1_824 ec12990_1786_1_587 (ec12990_1786_1_1610 e)

private theorem ec12990_1786_1_1623 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_236 (ec12990_1786_1_933 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_236 (ec12990_1786_1_47 e) (ec12990_1786_1_933 e) (ec12990_1786_1_1616 e)

private theorem ec12990_1786_1_1624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (ec12990_1786_1_47 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_236) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_236 (ec12990_1786_1_47 e) (ec12990_1786_1_933 e) (ec12990_1786_1_1616 e)

private theorem ec12990_1786_1_1625 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_47 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_236) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_236 (ec12990_1786_1_47 e) (ec12990_1786_1_933 e) (ec12990_1786_1_1616 e)

private theorem ec12990_1786_1_1626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_705 e) ec12990_1786_1_853 → @Eq Real (ec12990_1786_1_722 e) (ec12990_1786_1_705 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_623 ec12990_1786_1_853) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1156 e (ec12990_1786_1_722 e) (ec12990_1786_1_705 e) ec12990_1786_1_623 ec12990_1786_1_853 (ec12990_1786_1_1617 e)

private theorem ec12990_1786_1_1627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec12990_1786_1_113 (ec12990_1786_1_47 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_471 ec12990_1786_1_641) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1505 e (ec12990_1786_1_1274 e)

private theorem ec12990_1786_1_1628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_471 ec12990_1786_1_641) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1627 e (ec12990_1786_1_231 e ec_h0)

private theorem ec12990_1786_1_1629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec12990_1786_1_910) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1161 e ec12990_1786_1_910 Bool.false (nat_lit 32767999) (ec12990_1786_1_1621 e)

private theorem ec12990_1786_1_1630 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_364 e) (ec12990_1786_1_341 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_846 ec12990_1786_1_616) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1469 e (ec12990_1786_1_1306 e)

private theorem ec12990_1786_1_1631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_846 ec12990_1786_1_616) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1630 e (ec12990_1786_1_844 e ec_h0)

private theorem ec12990_1786_1_1632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_791) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1132 e ec12990_1786_1_791 Bool.false (nat_lit 65535999) (ec12990_1786_1_1628 e ec_h0)

private theorem ec12990_1786_1_1633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_297 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_224) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_224 (ec12990_1786_1_297 e) (ec12990_1786_1_897 e) (ec12990_1786_1_1623 e)

private theorem ec12990_1786_1_1634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_224 (ec12990_1786_1_897 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_224 (ec12990_1786_1_297 e) (ec12990_1786_1_897 e) (ec12990_1786_1_1623 e)

private theorem ec12990_1786_1_1635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (ec12990_1786_1_297 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_224) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_224 (ec12990_1786_1_297 e) (ec12990_1786_1_897 e) (ec12990_1786_1_1623 e)

private theorem ec12990_1786_1_1636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_811 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_911 ec12990_1786_1_811) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1155 e ec12990_1786_1_911 ec12990_1786_1_811 Bool.false Bool.false (ec12990_1786_1_1629 e)

private theorem ec12990_1786_1_1637 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_323 e) ec12990_1786_1_254) (Nat.add ec12990_1786_1_710 ec12990_1786_1_728) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1419 e (ec12990_1786_1_1375 e)

private theorem ec12990_1786_1_1638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_934) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1132 e ec12990_1786_1_934 Bool.false (nat_lit 65535999) (ec12990_1786_1_1631 e ec_h0)

private theorem ec12990_1786_1_1639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_155 e) (ec12990_1786_1_122 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_660 ec12990_1786_1_474) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1279 e (ec12990_1786_1_1524 e)

private theorem ec12990_1786_1_1640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_660 ec12990_1786_1_474) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1639 e (ec12990_1786_1_718 e ec_h0)

private theorem ec12990_1786_1_1641 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_883 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_802 ec12990_1786_1_883) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1126 e ec12990_1786_1_802 ec12990_1786_1_883 Bool.false Bool.true (ec12990_1786_1_1632 e ec_h0)

private theorem ec12990_1786_1_1642 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_47 e)) ec12990_1786_1_617 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_297 e) (ec12990_1786_1_47 e))) (Nat.add ec12990_1786_1_609 ec12990_1786_1_617) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec12990_1786_1_1150 e) (ec12990_1786_1_297 e) (ec12990_1786_1_47 e) ec12990_1786_1_609 ec12990_1786_1_617 (ec12990_1786_1_1633 e)

private theorem ec12990_1786_1_1643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_364 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_199) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_199 (ec12990_1786_1_364 e) (ec12990_1786_1_805 e) (ec12990_1786_1_1634 e)

private theorem ec12990_1786_1_1644 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_199 (ec12990_1786_1_805 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_199 (ec12990_1786_1_364 e) (ec12990_1786_1_805 e) (ec12990_1786_1_1634 e)

private theorem ec12990_1786_1_1645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (ec12990_1786_1_364 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_199) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_199 (ec12990_1786_1_364 e) (ec12990_1786_1_805 e) (ec12990_1786_1_1634 e)

private theorem ec12990_1786_1_1646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_323 e) (ec12990_1786_1_60 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_541 ec12990_1786_1_601) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1425 e (ec12990_1786_1_1379 e)

private theorem ec12990_1786_1_1647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_541 ec12990_1786_1_601) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1646 e (ec12990_1786_1_552 e)

private theorem ec12990_1786_1_1648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_607 ec12990_1786_1_760) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1368 e (ec12990_1786_1_1436 e)

private theorem ec12990_1786_1_1649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_807) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1109 e ec12990_1786_1_807 Bool.false (nat_lit 65535999) (ec12990_1786_1_1640 e ec_h0)

private theorem ec12990_1786_1_1650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) ec12990_1786_1_957 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_900 ec12990_1786_1_957) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1052 e ec12990_1786_1_900 ec12990_1786_1_957 Bool.true Bool.false (ec12990_1786_1_1648 e)

private theorem ec12990_1786_1_1651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 2799)) ec12990_1786_1_798) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1132 e ec12990_1786_1_798 Bool.false (nat_lit 2799) (ec12990_1786_1_1647 e)

private theorem ec12990_1786_1_1652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (ec12990_1786_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_163) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_163 (ec12990_1786_1_281 e) (ec12990_1786_1_732 e) (ec12990_1786_1_1644 e)

private theorem ec12990_1786_1_1653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_163 (ec12990_1786_1_732 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_163 (ec12990_1786_1_281 e) (ec12990_1786_1_732 e) (ec12990_1786_1_1644 e)

private theorem ec12990_1786_1_1654 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_281 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_163) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_163 (ec12990_1786_1_281 e) (ec12990_1786_1_732 e) (ec12990_1786_1_1644 e)

private theorem ec12990_1786_1_1655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_722 e) ec12990_1786_1_624 → @LT.lt Real Real.instLT (ec12990_1786_1_364 e) (ec12990_1786_1_722 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_595 ec12990_1786_1_624) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1154 e (ec12990_1786_1_364 e) (ec12990_1786_1_722 e) ec12990_1786_1_595 ec12990_1786_1_624 (ec12990_1786_1_1643 e)

private theorem ec12990_1786_1_1656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_323 e) ec12990_1786_1_254) (Nat.add ec12990_1786_1_540 ec12990_1786_1_569) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1426 e (ec12990_1786_1_1401 e)

private theorem ec12990_1786_1_1657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec12990_1786_1_74 ec12990_1786_1_278 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_659 ec12990_1786_1_497) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1308 e (ec12990_1786_1_1527 e)

private theorem ec12990_1786_1_1658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_659 ec12990_1786_1_497) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1657 e ec12990_1786_1_191

private theorem ec12990_1786_1_1659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (ec12990_1786_1_306 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_148) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_148 (ec12990_1786_1_306 e) (ec12990_1786_1_555 e) (ec12990_1786_1_1653 e)

private theorem ec12990_1786_1_1660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_306 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_148) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_148 (ec12990_1786_1_306 e) (ec12990_1786_1_555 e) (ec12990_1786_1_1653 e)

private theorem ec12990_1786_1_1661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_148 (ec12990_1786_1_555 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_148 (ec12990_1786_1_306 e) (ec12990_1786_1_555 e) (ec12990_1786_1_1653 e)

private theorem ec12990_1786_1_1662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) ec12990_1786_1_104 ec12990_1786_1_529 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_281 e) ec12990_1786_1_104) (Nat.add ec12990_1786_1_589 ec12990_1786_1_529) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1159 e (ec12990_1786_1_281 e) ec12990_1786_1_104 ec12990_1786_1_589 ec12990_1786_1_529 (ec12990_1786_1_1652 e)

private theorem ec12990_1786_1_1663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_306 e) ec12990_1786_1_574 → @Eq Real (ec12990_1786_1_306 e) (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_591 ec12990_1786_1_574) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1157 e (ec12990_1786_1_281 e) (ec12990_1786_1_306 e) ec12990_1786_1_591 ec12990_1786_1_574 (ec12990_1786_1_1654 e)

private theorem ec12990_1786_1_1664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1786_1_36 ec12990_1786_1_270 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_625 ec12990_1786_1_486) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1333 e (ec12990_1786_1_1508 e)

private theorem ec12990_1786_1_1665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_625 ec12990_1786_1_486) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1664 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec12990_1786_1_1666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.mul (Nat.succ (nat_lit 127999)) ec12990_1786_1_815) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1109 e ec12990_1786_1_815 Bool.false (nat_lit 127999) (ec12990_1786_1_1658 e)

private theorem ec12990_1786_1_1667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_584 e) (ec12990_1786_1_484 e)) (Nat.add ec12990_1786_1_579 ec12990_1786_1_511) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1395 e (ec12990_1786_1_1456 e)

private theorem ec12990_1786_1_1668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (ec12990_1786_1_28 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_98) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_98 (ec12990_1786_1_28 e) ec12990_1786_1_466 (ec12990_1786_1_1661 e)

private theorem ec12990_1786_1_1669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_98 ec12990_1786_1_466 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_98 (ec12990_1786_1_28 e) ec12990_1786_1_466 (ec12990_1786_1_1661 e)

private theorem ec12990_1786_1_1670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_1786_1_28 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_98) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_98 (ec12990_1786_1_28 e) ec12990_1786_1_466 (ec12990_1786_1_1661 e)

private theorem ec12990_1786_1_1671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_794) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1109 e ec12990_1786_1_794 Bool.false (nat_lit 65535999) (ec12990_1786_1_1665 e)

private theorem ec12990_1786_1_1672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_112 e) ec12990_1786_1_673 → @LE.le Real Real.instLE (ec12990_1786_1_306 e) (ec12990_1786_1_112 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_580 ec12990_1786_1_673) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1160 e (ec12990_1786_1_306 e) (ec12990_1786_1_112 e) ec12990_1786_1_580 ec12990_1786_1_673 (ec12990_1786_1_1660 e)

private theorem ec12990_1786_1_1673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_306 e) (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_576 ec12990_1786_1_559) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1424 e (ec12990_1786_1_1430 e)

private theorem ec12990_1786_1_1674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_576 ec12990_1786_1_559) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1673 e (ec12990_1786_1_294 e)

private theorem ec12990_1786_1_1675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.mul (Nat.succ (nat_lit 294911999)) ec12990_1786_1_795) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1109 e ec12990_1786_1_795 Bool.false (nat_lit 294911999) (ec12990_1786_1_1674 e)

private theorem ec12990_1786_1_1676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) ec12990_1786_1_817 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_801 ec12990_1786_1_817) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1108 e ec12990_1786_1_801 ec12990_1786_1_817 Bool.false Bool.false (ec12990_1786_1_1671 e)

private theorem ec12990_1786_1_1677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_61 ec12990_1786_1_291 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_61 ec12990_1786_1_270 ec12990_1786_1_291 (ec12990_1786_1_1669 e)

private theorem ec12990_1786_1_1678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) ec12990_1786_1_270 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_61) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_61 ec12990_1786_1_270 ec12990_1786_1_291 (ec12990_1786_1_1669 e)

private theorem ec12990_1786_1_1679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_270) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_61) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_61 ec12990_1786_1_270 ec12990_1786_1_291 (ec12990_1786_1_1669 e)

private theorem ec12990_1786_1_1680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec12990_1786_1_28 e))) (Nat.mul (nat_lit 4) ec12990_1786_1_562) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1153 e (ec12990_1786_1_28 e) ec12990_1786_1_562 (nat_lit 4) (ec12990_1786_1_1670 e)

private theorem ec12990_1786_1_1681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_1786_1_28 e)) (Nat.mul (nat_lit 2) ec12990_1786_1_563) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1158 e (ec12990_1786_1_28 e) ec12990_1786_1_563 (nat_lit 2) (ec12990_1786_1_1668 e)

private theorem ec12990_1786_1_1682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_47 e) ec12990_1786_1_277) (Nat.add ec12990_1786_1_619 ec12990_1786_1_504) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1361 e (ec12990_1786_1_1526 e)

private theorem ec12990_1786_1_1683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_281 e) ec12990_1786_1_104) (Nat.add ec12990_1786_1_608 ec12990_1786_1_444) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1334 e (ec12990_1786_1_1552 e)

private theorem ec12990_1786_1_1684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec12990_1786_1_121 (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_441 ec12990_1786_1_608) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1567 e (ec12990_1786_1_1318 e)

private theorem ec12990_1786_1_1685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_155 e) ec12990_1786_1_34) (Nat.add ec12990_1786_1_639 ec12990_1786_1_744) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1613 e (ec12990_1786_1_1260 e)

private theorem ec12990_1786_1_1686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_269 e) (ec12990_1786_1_501 e)) (Nat.add ec12990_1786_1_519 ec12990_1786_1_531) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1459 e (ec12990_1786_1_1429 e)

private theorem ec12990_1786_1_1687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e) ec12990_1786_1_11 ec12990_1786_1_167 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1147 e ec12990_1786_1_11 ec12990_1786_1_113 ec12990_1786_1_167 (ec12990_1786_1_1677 e)

private theorem ec12990_1786_1_1688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 ec12990_1786_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e ec12990_1786_1_11 ec12990_1786_1_113 ec12990_1786_1_167 (ec12990_1786_1_1677 e)

private theorem ec12990_1786_1_1689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) ec12990_1786_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 ec12990_1786_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e ec12990_1786_1_11 ec12990_1786_1_113 ec12990_1786_1_167 (ec12990_1786_1_1677 e)

private theorem ec12990_1786_1_1690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec12990_1786_1_270) (Nat.mul (nat_lit 595) ec12990_1786_1_545) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1164 e (nat_lit 595) (ec12990_1786_1_1678 e)

private theorem ec12990_1786_1_1691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_1786_1_270)) (Nat.mul (nat_lit 100) ec12990_1786_1_544) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1153 e ec12990_1786_1_270 ec12990_1786_1_544 (nat_lit 100) (ec12990_1786_1_1679 e)

private theorem ec12990_1786_1_1692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec12990_1786_1_270) (Nat.mul (nat_lit 1) ec12990_1786_1_545) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1164 e (nat_lit 1) (ec12990_1786_1_1678 e)

private theorem ec12990_1786_1_1693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_506 ec12990_1786_1_651) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1619 e (ec12990_1786_1_1270 e ec_h0)

private theorem ec12990_1786_1_1694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1786_1_34 ec12990_1786_1_172 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_611 ec12990_1786_1_855) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1380 e (ec12990_1786_1_1535 e)

private theorem ec12990_1786_1_1695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_611 ec12990_1786_1_855) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1694 e ec12990_1786_1_189

private theorem ec12990_1786_1_1696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) ec12990_1786_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_1786_1_507 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1151 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21760664679276348856993627680)) (ec12990_1786_1_1687 e)

private theorem ec12990_1786_1_1697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_1786_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_1786_1_507 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1148 e (nat_lit 1) ec12990_1786_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21760664679276348856993627680)) (ec12990_1786_1_1687 e)

private theorem ec12990_1786_1_1698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_47 e) ec12990_1786_1_620 → @LE.le Real Real.instLE ec12990_1786_1_113 (ec12990_1786_1_47 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_533 ec12990_1786_1_620) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1160 e ec12990_1786_1_113 (ec12990_1786_1_47 e) ec12990_1786_1_533 ec12990_1786_1_620 (ec12990_1786_1_1688 e)

private theorem ec12990_1786_1_1699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) ec12990_1786_1_103 ec12990_1786_1_534 → @LT.lt Real Real.instLT ec12990_1786_1_280 ec12990_1786_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_560 ec12990_1786_1_534) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1154 e ec12990_1786_1_280 ec12990_1786_1_103 ec12990_1786_1_560 ec12990_1786_1_534 (ec12990_1786_1_1691 e)

private theorem ec12990_1786_1_1700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_273 e) (ec12990_1786_1_300 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_665 ec12990_1786_1_731) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1574 e (ec12990_1786_1_1345 e)

private theorem ec12990_1786_1_1701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_665 ec12990_1786_1_731) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1700 e (ec12990_1786_1_490 e)

private theorem ec12990_1786_1_1702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 199)) ec12990_1786_1_810) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1132 e ec12990_1786_1_810 Bool.false (nat_lit 199) (ec12990_1786_1_1693 e ec_h0)

private theorem ec12990_1786_1_1703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec12990_1786_1_935) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1109 e ec12990_1786_1_935 Bool.false (nat_lit 32767999) (ec12990_1786_1_1695 e)

private theorem ec12990_1786_1_1704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1786_1_113 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add (nat_lit 0) ec12990_1786_1_528) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1157 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_113 (nat_lit 0) ec12990_1786_1_528 (ec12990_1786_1_1152 e) (ec12990_1786_1_1689 e)

private theorem ec12990_1786_1_1705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add (nat_lit 0) ec12990_1786_1_528) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1704 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec12990_1786_1_1706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_1786_1_65) (Nat.mul (nat_lit 70) ec12990_1786_1_523) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1163 e (nat_lit 70) (ec12990_1786_1_1696 e)

private theorem ec12990_1786_1_1707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec12990_1786_1_65) (Nat.mul (nat_lit 3) ec12990_1786_1_523) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1163 e (nat_lit 3) (ec12990_1786_1_1696 e)

private theorem ec12990_1786_1_1708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_1786_1_65) (Nat.mul (nat_lit 1048576) ec12990_1786_1_523) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1163 e (nat_lit 1048576) (ec12990_1786_1_1696 e)

private theorem ec12990_1786_1_1709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_1786_1_65)) (Nat.mul (nat_lit 18446744073709551616) ec12990_1786_1_524) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1153 e ec12990_1786_1_65 ec12990_1786_1_524 (nat_lit 18446744073709551616) (ec12990_1786_1_1697 e)

private theorem ec12990_1786_1_1710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec12990_1786_1_898) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1161 e ec12990_1786_1_898 Bool.false (nat_lit 32767999) (ec12990_1786_1_1701 e)

private theorem ec12990_1786_1_1711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) ec12990_1786_1_964 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_937 ec12990_1786_1_964) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1108 e ec12990_1786_1_937 ec12990_1786_1_964 Bool.false Bool.false (ec12990_1786_1_1703 e)

private theorem ec12990_1786_1_1712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add (nat_lit 0) ec12990_1786_1_523) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1154 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_1786_1_65 (nat_lit 0) ec12990_1786_1_523 (ec12990_1786_1_1152 e) (ec12990_1786_1_1696 e)

private theorem ec12990_1786_1_1713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add (nat_lit 0) ec12990_1786_1_523) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1712 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec12990_1786_1_1714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec12990_1786_1_543) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1161 e ec12990_1786_1_543 Bool.false (nat_lit 32767999) (ec12990_1786_1_1705 e)

private theorem ec12990_1786_1_1715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_281 e) ec12990_1786_1_589 → @LT.lt Real Real.instLT ec12990_1786_1_121 (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_538 ec12990_1786_1_589) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1154 e ec12990_1786_1_121 (ec12990_1786_1_281 e) ec12990_1786_1_538 ec12990_1786_1_589 (ec12990_1786_1_1709 e)

private theorem ec12990_1786_1_1716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_501 e) (ec12990_1786_1_117 e)) (Nat.add ec12990_1786_1_496 ec12990_1786_1_542) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1510 e (ec12990_1786_1_1444 e)

private theorem ec12990_1786_1_1717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1786_1_254 ec12990_1786_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_565 ec12990_1786_1_442) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1409 e (ec12990_1786_1_1550 e)

private theorem ec12990_1786_1_1718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_565 ec12990_1786_1_442) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1717 e ec12990_1786_1_343

private theorem ec12990_1786_1_1719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_1017 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_901 ec12990_1786_1_1017) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1155 e ec12990_1786_1_901 ec12990_1786_1_1017 Bool.false Bool.false (ec12990_1786_1_1710 e)

private theorem ec12990_1786_1_1720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_593 e) (ec12990_1786_1_571 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_734 ec12990_1786_1_912) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1330 e (ec12990_1786_1_1609 e)

private theorem ec12990_1786_1_1721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 5440166169819087211820776007)) ec12990_1786_1_530) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1161 e ec12990_1786_1_530 Bool.true (nat_lit 5440166169819087211820776007) (ec12990_1786_1_1713 e)

private theorem ec12990_1786_1_1722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_786 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_572 ec12990_1786_1_786) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1155 e ec12990_1786_1_572 ec12990_1786_1_786 Bool.false Bool.true (ec12990_1786_1_1714 e)

private theorem ec12990_1786_1_1723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 2799)) ec12990_1786_1_759) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1132 e ec12990_1786_1_759 Bool.false (nat_lit 2799) (ec12990_1786_1_1718 e)

private theorem ec12990_1786_1_1724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_740 ec12990_1786_1_927) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1466 e (ec12990_1786_1_1512 e ec_h0)

private theorem ec12990_1786_1_1725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_653 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_269 e) (ec12990_1786_1_501 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_674 ec12990_1786_1_767) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1127 e (ec12990_1786_1_653 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_269 e) (ec12990_1786_1_501 e)) ec12990_1786_1_674 ec12990_1786_1_767 (ec12990_1786_1_1121 e ec12990_1786_1_400 (ec12990_1786_1_653 e) (ec12990_1786_1_1093 e) (ec12990_1786_1_1174 e)) (ec12990_1786_1_1686 e)

private theorem ec12990_1786_1_1726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_907 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_551 ec12990_1786_1_907) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1155 e ec12990_1786_1_551 ec12990_1786_1_907 Bool.true Bool.true (ec12990_1786_1_1721 e)

private theorem ec12990_1786_1_1727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) ec12990_1786_1_982 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_984 ec12990_1786_1_982) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1052 e ec12990_1786_1_984 ec12990_1786_1_982 Bool.true Bool.true (ec12990_1786_1_1724 e ec_h0)

private theorem ec12990_1786_1_1728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec12990_1786_1_121 (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_454 ec12990_1786_1_578) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1582 e (ec12990_1786_1_1411 e)

private theorem ec12990_1786_1_1729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_281 e) ec12990_1786_1_104) (Nat.add ec12990_1786_1_578 ec12990_1786_1_461) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1423 e (ec12990_1786_1_1569 e)

private theorem ec12990_1786_1_1730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_997 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_762 ec12990_1786_1_997) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1126 e ec12990_1786_1_762 ec12990_1786_1_997 Bool.false Bool.false (ec12990_1786_1_1723 e)

private theorem ec12990_1786_1_1731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_593 e) ec12990_1786_1_288) (Nat.add ec12990_1786_1_535 ec12990_1786_1_498) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1480 e (ec12990_1786_1_1528 e)

private theorem ec12990_1786_1_1732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_441 ec12990_1786_1_608) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1684 e (ec12990_1786_1_1225 e ec_h0)

private theorem ec12990_1786_1_1733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1786_1_36 ec12990_1786_1_270 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_750 ec12990_1786_1_545) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1249 e (ec12990_1786_1_1678 e)

private theorem ec12990_1786_1_1734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_750 ec12990_1786_1_545) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1733 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec12990_1786_1_1735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_647 e) (ec12990_1786_1_775 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_649 ec12990_1786_1_776) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1267 e (ec12990_1786_1_1667 e)

private theorem ec12990_1786_1_1736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec12990_1786_1_74 ec12990_1786_1_278 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_757 ec12990_1786_1_568) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1231 e (ec12990_1786_1_1690 e)

private theorem ec12990_1786_1_1737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_757 ec12990_1786_1_568) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1736 e ec12990_1786_1_191

private theorem ec12990_1786_1_1738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 655359998)) ec12990_1786_1_774) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1132 e ec12990_1786_1_774 Bool.true (nat_lit 655359998) (ec12990_1786_1_1732 e ec_h0)

private theorem ec12990_1786_1_1739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_303 e) (ec12990_1786_1_157 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_699 ec12990_1786_1_681) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1515 e (ec12990_1786_1_1499 e)

private theorem ec12990_1786_1_1740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_699 ec12990_1786_1_681) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1739 e (ec12990_1786_1_243 e)

private theorem ec12990_1786_1_1741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_484 e) ec12990_1786_1_104) (Nat.add ec12990_1786_1_511 ec12990_1786_1_444) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1475 e (ec12990_1786_1_1552 e)

private theorem ec12990_1786_1_1742 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_300 e) (ec12990_1786_1_213 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_522 ec12990_1786_1_845) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1496 e (ec12990_1786_1_1540 e)

private theorem ec12990_1786_1_1743 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_522 ec12990_1786_1_845) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1742 e (ec12990_1786_1_792 e ec_h0)

private theorem ec12990_1786_1_1744 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_880) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1161 e ec12990_1786_1_880 Bool.false (nat_lit 65535999) (ec12990_1786_1_1734 e)

private theorem ec12990_1786_1_1745 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 127999)) ec12990_1786_1_887) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1161 e ec12990_1786_1_887 Bool.false (nat_lit 127999) (ec12990_1786_1_1737 e)

private theorem ec12990_1786_1_1746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1123 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_255 e) ec12990_1786_1_104) (Nat.add ec12990_1786_1_481 ec12990_1786_1_444) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1492 e (ec12990_1786_1_1552 e)

private theorem ec12990_1786_1_1747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_972 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_777 ec12990_1786_1_972) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1126 e ec12990_1786_1_777 ec12990_1786_1_972 Bool.true Bool.true (ec12990_1786_1_1738 e ec_h0)

private theorem ec12990_1786_1_1748 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_649 ec12990_1786_1_776) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1735 e (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec12990_1786_1_484 e) (ec12990_1786_1_255 e) (ec12990_1786_1_206 e) (ec12990_1786_1_647 e) (ec12990_1786_1_775 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec12990_1786_1_539 e (ec12990_1786_1_255 e)) (ec12990_1786_1_647 e) (ec12990_1786_1_702 e) (ec12990_1786_1_494 e (ec12990_1786_1_255 e) (ec12990_1786_1_583 e) (ec12990_1786_1_350 e) (ec12990_1786_1_702 e) (ec12990_1786_1_492 e) (ec12990_1786_1_262 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec12990_1786_1_255 e) (ec12990_1786_1_583 e) ec12990_1786_1_65 (ec12990_1786_1_583 e) (ec12990_1786_1_588 e))) (ec12990_1786_1_259 e (ec12990_1786_1_484 e) (ec12990_1786_1_350 e) (ec12990_1786_1_583 e) (ec12990_1786_1_702 e) (ec12990_1786_1_262 e) (ec12990_1786_1_492 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec12990_1786_1_255 e) ec12990_1786_1_65 (ec12990_1786_1_583 e) (ec12990_1786_1_583 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec12990_1786_1_583 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec12990_1786_1_484 e) (ec12990_1786_1_71 e) ec12990_1786_1_65 (ec12990_1786_1_584 e) (ec12990_1786_1_484 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec12990_1786_1_584 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec12990_1786_1_583 e) (ec12990_1786_1_484 e) (ec12990_1786_1_583 e) (ec12990_1786_1_494 e ec12990_1786_1_65 (ec12990_1786_1_583 e) ec12990_1786_1_65 (ec12990_1786_1_583 e) (ec12990_1786_1_492 e) ec12990_1786_1_81 (ec12990_1786_1_588 e)) (ec12990_1786_1_492 e))) (ec12990_1786_1_204 e))

private theorem ec12990_1786_1_1749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec12990_1786_1_891) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1161 e ec12990_1786_1_891 Bool.false (nat_lit 65535) (ec12990_1786_1_1740 e)

private theorem ec12990_1786_1_1750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec12990_1786_1_922) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1109 e ec12990_1786_1_922 Bool.false (nat_lit 32767999) (ec12990_1786_1_1743 e ec_h0)

private theorem ec12990_1786_1_1751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_364 e) (ec12990_1786_1_341 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_824 ec12990_1786_1_587) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1622 e (ec12990_1786_1_1397 e)

private theorem ec12990_1786_1_1752 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_824 ec12990_1786_1_587) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1751 e (ec12990_1786_1_844 e ec_h0)

private theorem ec12990_1786_1_1753 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_303 e) (ec12990_1786_1_157 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_472 ec12990_1786_1_437) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1543 e (ec12990_1786_1_1520 e)

private theorem ec12990_1786_1_1754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_889 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_885 ec12990_1786_1_889) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1155 e ec12990_1786_1_885 ec12990_1786_1_889 Bool.false Bool.false (ec12990_1786_1_1744 e)

private theorem ec12990_1786_1_1755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_472 ec12990_1786_1_437) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1753 e (ec12990_1786_1_243 e)

private theorem ec12990_1786_1_1756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_871 ec12990_1786_1_840) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1484 e (ec12990_1786_1_1575 e)

private theorem ec12990_1786_1_1757 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 1799)) ec12990_1786_1_914) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1132 e ec12990_1786_1_914 Bool.false (nat_lit 1799) (ec12990_1786_1_1748 e)

private theorem ec12990_1786_1_1758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_863 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_894 ec12990_1786_1_863) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1155 e ec12990_1786_1_894 ec12990_1786_1_863 Bool.false Bool.false (ec12990_1786_1_1749 e)

private theorem ec12990_1786_1_1759 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) ec12990_1786_1_925 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_924 ec12990_1786_1_925) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1108 e ec12990_1786_1_924 ec12990_1786_1_925 Bool.false Bool.false (ec12990_1786_1_1750 e ec_h0)

private theorem ec12990_1786_1_1760 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec12990_1786_1_921) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1109 e ec12990_1786_1_921 Bool.false (nat_lit 32767999) (ec12990_1786_1_1752 e ec_h0)

private theorem ec12990_1786_1_1761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec12990_1786_1_737) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1132 e ec12990_1786_1_737 Bool.false (nat_lit 65535) (ec12990_1786_1_1755 e)

private theorem ec12990_1786_1_1762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_861 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_919 ec12990_1786_1_861) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1126 e ec12990_1786_1_919 ec12990_1786_1_861 Bool.false Bool.false (ec12990_1786_1_1757 e)

private theorem ec12990_1786_1_1763 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_303 e) (ec12990_1786_1_157 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_479 ec12990_1786_1_458) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1559 e (ec12990_1786_1_1546 e)

private theorem ec12990_1786_1_1764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_479 ec12990_1786_1_458) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1763 e (ec12990_1786_1_243 e)

private theorem ec12990_1786_1_1765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_674 ec12990_1786_1_767) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1725 e (ec12990_1786_1_1201 e ec_h0)

private theorem ec12990_1786_1_1766 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec12990_1786_1_280 ec12990_1786_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_502 ec12990_1786_1_460) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1548 e (ec12990_1786_1_1568 e)

private theorem ec12990_1786_1_1767 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_502 ec12990_1786_1_460) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1766 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec12990_1786_1_1768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec12990_1786_1_745) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1109 e ec12990_1786_1_745 Bool.false (nat_lit 65535) (ec12990_1786_1_1764 e)

private theorem ec12990_1786_1_1769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_273 e) (ec12990_1786_1_112 e)) (Nat.add ec12990_1786_1_666 ec12990_1786_1_673) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1573 e (ec12990_1786_1_1533 e)

private theorem ec12990_1786_1_1770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_916) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1132 e ec12990_1786_1_916 Bool.false (nat_lit 65535999) (ec12990_1786_1_1765 e ec_h0)

private theorem ec12990_1786_1_1771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_454 ec12990_1786_1_578) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1728 e (ec12990_1786_1_1225 e ec_h0)

private theorem ec12990_1786_1_1772 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.mul (Nat.succ (nat_lit 2399999)) ec12990_1786_1_748) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1109 e ec12990_1786_1_748 Bool.true (nat_lit 2399999) (ec12990_1786_1_1767 e)

private theorem ec12990_1786_1_1773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_734 ec12990_1786_1_912) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1720 e (ec12990_1786_1_1264 e ec_h0)

private theorem ec12990_1786_1_1774 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) ec12990_1786_1_983 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_751 ec12990_1786_1_983) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1108 e ec12990_1786_1_751 ec12990_1786_1_983 Bool.false Bool.false (ec12990_1786_1_1768 e)

private theorem ec12990_1786_1_1775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_155 e) (ec12990_1786_1_122 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_640 ec12990_1786_1_692) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1612 e (ec12990_1786_1_1482 e)

private theorem ec12990_1786_1_1776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_640 ec12990_1786_1_692) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1775 e (ec12990_1786_1_718 e ec_h0)

private theorem ec12990_1786_1_1777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_857 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_920 ec12990_1786_1_857) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1126 e ec12990_1786_1_920 ec12990_1786_1_857 Bool.false Bool.true (ec12990_1786_1_1770 e ec_h0)

private theorem ec12990_1786_1_1778 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_593 e) ec12990_1786_1_288) (Nat.add ec12990_1786_1_736 ec12990_1786_1_567) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1329 e (ec12990_1786_1_1692 e)

private theorem ec12990_1786_1_1779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.mul (Nat.succ (nat_lit 294911998)) ec12990_1786_1_763) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1109 e ec12990_1786_1_763 Bool.true (nat_lit 294911998) (ec12990_1786_1_1771 e ec_h0)

private theorem ec12990_1786_1_1780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) ec12990_1786_1_981 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_755 ec12990_1786_1_981) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1108 e ec12990_1786_1_755 ec12990_1786_1_981 Bool.true Bool.false (ec12990_1786_1_1772 e)

private theorem ec12990_1786_1_1781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_653 e) (ec12990_1786_1_704 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_677 ec12990_1786_1_765) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1238 e (ec12990_1786_1_1731 e)

private theorem ec12990_1786_1_1782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec12990_1786_1_974) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1161 e ec12990_1786_1_974 Bool.false (nat_lit 32767999) (ec12990_1786_1_1773 e ec_h0)

private theorem ec12990_1786_1_1783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec12990_1786_1_875) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1161 e ec12990_1786_1_875 Bool.false (nat_lit 65535999) (ec12990_1786_1_1776 e ec_h0)

private theorem ec12990_1786_1_1784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_886 ec12990_1786_1_800) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1381 e (ec12990_1786_1_1675 e)

private theorem ec12990_1786_1_1785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_300 e) (ec12990_1786_1_213 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_729 ec12990_1786_1_899) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1372 e (ec12990_1786_1_1685 e)

private theorem ec12990_1786_1_1786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_729 ec12990_1786_1_899) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1785 e (ec12990_1786_1_792 e ec_h0)

private theorem ec12990_1786_1_1787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_954 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_881 ec12990_1786_1_954) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1155 e ec12990_1786_1_881 ec12990_1786_1_954 Bool.false Bool.false (ec12990_1786_1_1783 e ec_h0)

private theorem ec12990_1786_1_1788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_484 e) (ec12990_1786_1_453 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_698 ec12990_1786_1_909) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1470 e (ec12990_1786_1_1637 e)

private theorem ec12990_1786_1_1789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_698 ec12990_1786_1_909) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1788 e (ec12990_1786_1_452 e)

private theorem ec12990_1786_1_1790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec12990_1786_1_968) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1161 e ec12990_1786_1_968 Bool.false (nat_lit 32767999) (ec12990_1786_1_1786 e ec_h0)

private theorem ec12990_1786_1_1791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 999)) ec12990_1786_1_969) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1161 e ec12990_1786_1_969 Bool.false (nat_lit 999) (ec12990_1786_1_1789 e)

private theorem ec12990_1786_1_1792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_323 e) (ec12990_1786_1_60 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_713 ec12990_1786_1_575) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1418 e (ec12990_1786_1_1681 e)

private theorem ec12990_1786_1_1793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_713 ec12990_1786_1_575) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1792 e (ec12990_1786_1_552 e)

private theorem ec12990_1786_1_1794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_484 e) (ec12990_1786_1_453 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_499 ec12990_1786_1_782) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1476 e (ec12990_1786_1_1656 e)

private theorem ec12990_1786_1_1795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_499 ec12990_1786_1_782) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1794 e (ec12990_1786_1_452 e)

private theorem ec12990_1786_1_1796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_867 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_971 ec12990_1786_1_867) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1155 e ec12990_1786_1_971 ec12990_1786_1_867 Bool.false Bool.false (ec12990_1786_1_1791 e)

private theorem ec12990_1786_1_1797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 999)) ec12990_1786_1_862) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1161 e ec12990_1786_1_862 Bool.false (nat_lit 999) (ec12990_1786_1_1793 e)

private theorem ec12990_1786_1_1798 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_812 ec12990_1786_1_467) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1618 e ec_h0 (ec12990_1786_1_1576 e)

private theorem ec12990_1786_1_1799 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_1786_1_254 ec12990_1786_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_726 ec12990_1786_1_527) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1391 e (ec12990_1786_1_1707 e)

private theorem ec12990_1786_1_1800 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_726 ec12990_1786_1_527) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1799 e ec12990_1786_1_343

private theorem ec12990_1786_1_1801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 2799)) ec12990_1786_1_896) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1132 e ec12990_1786_1_896 Bool.false (nat_lit 2799) (ec12990_1786_1_1795 e)

private theorem ec12990_1786_1_1802 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_809 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_902 ec12990_1786_1_809) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1126 e ec12990_1786_1_902 ec12990_1786_1_809 Bool.false Bool.false (ec12990_1786_1_1801 e)

private theorem ec12990_1786_1_1803 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_979 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_905 ec12990_1786_1_979) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1126 e ec12990_1786_1_905 ec12990_1786_1_979 Bool.true Bool.false (ec12990_1786_1_1798 e ec_h0)

private theorem ec12990_1786_1_1804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 999)) ec12990_1786_1_854) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1161 e ec12990_1786_1_854 Bool.false (nat_lit 999) (ec12990_1786_1_1800 e)

private theorem ec12990_1786_1_1805 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_155 e) (ec12990_1786_1_653 e)) (Nat.add ec12990_1786_1_639 ec12990_1786_1_650) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1614 e (ec12990_1786_1_1594 e)

private theorem ec12990_1786_1_1806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_297 e) (ec12990_1786_1_152 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_687 ec12990_1786_1_612) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1572 e (ec12990_1786_1_1635 e)

private theorem ec12990_1786_1_1807 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_687 ec12990_1786_1_612) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1806 e (ec12990_1786_1_242 e)

private theorem ec12990_1786_1_1808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_988 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_859 ec12990_1786_1_988) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1155 e ec12990_1786_1_859 ec12990_1786_1_988 Bool.false Bool.false (ec12990_1786_1_1804 e)

private theorem ec12990_1786_1_1809 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec12990_1786_1_858) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1161 e ec12990_1786_1_858 Bool.false (nat_lit 32767999) (ec12990_1786_1_1807 e)

private theorem ec12990_1786_1_1810 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_501 e) (ec12990_1786_1_66 e ec12990_1786_1_277) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_509 ec12990_1786_1_793) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1511 e (ec12990_1786_1_1682 e)

private theorem ec12990_1786_1_1811 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_306 e) (ec12990_1786_1_112 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_580 ec12990_1786_1_673) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1672 e (ec12990_1786_1_1533 e)

private theorem ec12990_1786_1_1812 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_580 ec12990_1786_1_673) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1811 e (ec12990_1786_1_526 e ec_h0)

private theorem ec12990_1786_1_1813 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_484 e) ec12990_1786_1_104) (Nat.add ec12990_1786_1_697 ec12990_1786_1_529) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1468 e (ec12990_1786_1_1708 e)

private theorem ec12990_1786_1_1814 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 294911999)) ec12990_1786_1_841) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1161 e ec12990_1786_1_841 Bool.false (nat_lit 294911999) (ec12990_1786_1_1812 e ec_h0)

private theorem ec12990_1786_1_1815 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (Nat.add (Nat.add ec12990_1786_1_1169 ec12990_1786_1_1171) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec12990_1786_1_562) ec12990_1786_1_697)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (Nat.add ec12990_1786_1_1169 ec12990_1786_1_1171) s → @LE.le Real Real.instLE (ec12990_1786_1_484 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec12990_1786_1_28 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1536 e (ec12990_1786_1_1680 e)

private theorem ec12990_1786_1_1816 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (Nat.add (Nat.add ec12990_1786_1_1169 ec12990_1786_1_1171) (Nat.mul (Nat.succ (nat_lit 499)) (Nat.add (Nat.mul (nat_lit 4) ec12990_1786_1_562) ec12990_1786_1_697)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (Nat.add ec12990_1786_1_1169 ec12990_1786_1_1171) s → @LE.le Real Real.instLE (ec12990_1786_1_484 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec12990_1786_1_28 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1815 e (nat_lit 499)

private theorem ec12990_1786_1_1817 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (Nat.add ec12990_1786_1_1169 ec12990_1786_1_1171) s → @LE.le Real Real.instLE (ec12990_1786_1_484 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec12990_1786_1_28 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1816 e ((by decide +kernel))

private theorem ec12990_1786_1_1818 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348856993627680) ec12990_1786_1_507 (ec12990_1786_1_1145 e)) (Nat.add ec12990_1786_1_1169 ec12990_1786_1_1171) Bool.true → @LE.le Real Real.instLE (ec12990_1786_1_484 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec12990_1786_1_28 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1817 e Bool.true

private theorem ec12990_1786_1_1819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_900 ec12990_1786_1_957) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1650 e (ec12990_1786_1_1597 e ec_h0)

private theorem ec12990_1786_1_1820 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_994 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_847 ec12990_1786_1_994) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1155 e ec12990_1786_1_847 ec12990_1786_1_994 Bool.false Bool.true (ec12990_1786_1_1814 e ec_h0)

private theorem ec12990_1786_1_1821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1786_1_312 e) (ec12990_1786_1_349 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_462 ec12990_1786_1_772) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1556 e (ec12990_1786_1_1683 e)

private theorem ec12990_1786_1_1822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_462 ec12990_1786_1_772) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1821 e (ec12990_1786_1_390 e)

private theorem ec12990_1786_1_1823 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_593 e) (ec12990_1786_1_571 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_536 ec12990_1786_1_768) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1485 e (ec12990_1786_1_1716 e)

private theorem ec12990_1786_1_1824 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) ec12990_1786_1_1061 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1045 e) (Nat.add ec12990_1786_1_1015 ec12990_1786_1_1061) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1052 e ec12990_1786_1_1015 ec12990_1786_1_1061 Bool.true Bool.true (ec12990_1786_1_1819 e ec_h0)

private theorem ec12990_1786_1_1825 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_297 e) (ec12990_1786_1_47 e))) (Nat.add ec12990_1786_1_609 ec12990_1786_1_617) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1642 e (ec12990_1786_1_1625 e)

private theorem ec12990_1786_1_1826 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1786_1_364 e) (ec12990_1786_1_722 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_595 ec12990_1786_1_624) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1655 e (ec12990_1786_1_1615 e)

private theorem ec12990_1786_1_1827 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (ec12990_1786_1_364 e) ec12990_1786_1_606 → @Eq Real (ec12990_1786_1_364 e) (ec12990_1786_1_341 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_830 ec12990_1786_1_606) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1157 e (ec12990_1786_1_341 e) (ec12990_1786_1_364 e) ec12990_1786_1_830 ec12990_1786_1_606 (ec12990_1786_1_1825 e)

private theorem ec12990_1786_1_1828 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1786_1_521 e) (ec12990_1786_1_550 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_547 ec12990_1786_1_746) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1460 e (ec12990_1786_1_1741 e)

private theorem ec12990_1786_1_1829 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_919 ec12990_1786_1_861) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1762 e (ec12990_1786_1_1417 e ec_h0)

private theorem ec12990_1786_1_1830 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_1786_1_269 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_255 e) ec12990_1786_1_104) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_537 ec12990_1786_1_738) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1474 e (ec12990_1786_1_1746 e)

private theorem ec12990_1786_1_1831 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_537 ec12990_1786_1_738) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1830 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec12990_1786_1_255 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_255 e) (ec12990_1786_1_1168 e)))

private theorem ec12990_1786_1_1832 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 999)) ec12990_1786_1_865) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1132 e ec12990_1786_1_865 Bool.true (nat_lit 999) (ec12990_1786_1_1831 e)

private theorem ec12990_1786_1_1833 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1786_1_312 e) (ec12990_1786_1_349 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_476 ec12990_1786_1_764) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1571 e (ec12990_1786_1_1729 e)

private theorem ec12990_1786_1_1834 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_476 ec12990_1786_1_764) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1833 e (ec12990_1786_1_390 e)

private theorem ec12990_1786_1_1835 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_547 ec12990_1786_1_746) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1828 e (ec12990_1786_1_1185 e ec_h0)

private theorem ec12990_1786_1_1836 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) ec12990_1786_1_813 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_879 ec12990_1786_1_813) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1108 e ec12990_1786_1_879 ec12990_1786_1_813 Bool.true Bool.false (ec12990_1786_1_1834 e)

private theorem ec12990_1786_1_1837 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec12990_1786_1_113 (ec12990_1786_1_47 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_533 ec12990_1786_1_620) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1698 e (ec12990_1786_1_1624 e)

private theorem ec12990_1786_1_1838 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_533 ec12990_1786_1_620) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1837 e (ec12990_1786_1_231 e ec_h0)

private theorem ec12990_1786_1_1839 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_1004 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_870 ec12990_1786_1_1004) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1126 e ec12990_1786_1_870 ec12990_1786_1_1004 Bool.true Bool.true (ec12990_1786_1_1832 e)

private theorem ec12990_1786_1_1840 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_306 e) (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_591 ec12990_1786_1_574) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1663 e (ec12990_1786_1_1659 e)

private theorem ec12990_1786_1_1841 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_591 ec12990_1786_1_574) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1840 e (ec12990_1786_1_294 e)

private theorem ec12990_1786_1_1842 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_536 ec12990_1786_1_768) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1823 e (ec12990_1786_1_1264 e ec_h0)

private theorem ec12990_1786_1_1843 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.mul (Nat.succ (nat_lit 999)) ec12990_1786_1_873) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1132 e ec12990_1786_1_873 Bool.true (nat_lit 999) (ec12990_1786_1_1835 e ec_h0)

private theorem ec12990_1786_1_1844 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec12990_1786_1_804) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1161 e ec12990_1786_1_804 Bool.false (nat_lit 32767999) (ec12990_1786_1_1838 e ec_h0)

private theorem ec12990_1786_1_1845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 294911999)) ec12990_1786_1_803) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1161 e ec12990_1786_1_803 Bool.false (nat_lit 294911999) (ec12990_1786_1_1841 e)

private theorem ec12990_1786_1_1846 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec12990_1786_1_890) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1109 e ec12990_1786_1_890 Bool.false (nat_lit 32767999) (ec12990_1786_1_1842 e ec_h0)

private theorem ec12990_1786_1_1847 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_936 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_882 ec12990_1786_1_936) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1126 e ec12990_1786_1_882 ec12990_1786_1_936 Bool.true Bool.false (ec12990_1786_1_1843 e ec_h0)

private theorem ec12990_1786_1_1848 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_930 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_814 ec12990_1786_1_930) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1155 e ec12990_1786_1_814 ec12990_1786_1_930 Bool.false Bool.true (ec12990_1786_1_1844 e ec_h0)

private theorem ec12990_1786_1_1849 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) ec12990_1786_1_993 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_895 ec12990_1786_1_993) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1108 e ec12990_1786_1_895 ec12990_1786_1_993 Bool.false Bool.false (ec12990_1786_1_1846 e ec_h0)

private theorem ec12990_1786_1_1850 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_801 ec12990_1786_1_817) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1676 e (ec12990_1786_1_1666 e)

private theorem ec12990_1786_1_1851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_1786_1_1150 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_1786_1_281 e) ec12990_1786_1_104) (Nat.add ec12990_1786_1_589 ec12990_1786_1_529) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1662 e (ec12990_1786_1_1708 e)

private theorem ec12990_1786_1_1852 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec12990_1786_1_121 (ec12990_1786_1_281 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_538 ec12990_1786_1_589) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1715 e (ec12990_1786_1_1652 e)

private theorem ec12990_1786_1_1853 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_827 ec12990_1786_1_742) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1599 e (ec12990_1786_1_1761 e)

private theorem ec12990_1786_1_1854 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_374 e) (ec12990_1786_1_346 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_657 ec12990_1786_1_878) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1591 e (ec12990_1786_1_1769 e)

private theorem ec12990_1786_1_1855 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_657 ec12990_1786_1_878) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1854 e (ec12990_1786_1_955 e ec_h0)

private theorem ec12990_1786_1_1856 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec12990_1786_1_951) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1161 e ec12990_1786_1_951 Bool.false (nat_lit 32767999) (ec12990_1786_1_1855 e ec_h0)

private theorem ec12990_1786_1_1857 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec12990_1786_1_280 ec12990_1786_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_560 ec12990_1786_1_534) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1699 e (ec12990_1786_1_1706 e)

private theorem ec12990_1786_1_1858 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_560 ec12990_1786_1_534) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1857 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec12990_1786_1_1859 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_1786_1_653 e) (ec12990_1786_1_704 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_645 ec12990_1786_1_869) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1607 e (ec12990_1786_1_1778 e)

private theorem ec12990_1786_1_1860 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 1744639)) ec12990_1786_1_778) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1161 e ec12990_1786_1_778 Bool.true (nat_lit 1744639) (ec12990_1786_1_1858 e)

private theorem ec12990_1786_1_1861 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1786_1_521 e) (ec12990_1786_1_550 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_716 ec12990_1786_1_842) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1467 e (ec12990_1786_1_1813 e)

private theorem ec12990_1786_1_1862 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_538 ec12990_1786_1_589) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1852 e (ec12990_1786_1_1225 e ec_h0)

private theorem ec12990_1786_1_1863 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_859 ec12990_1786_1_988) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1808 e (ec12990_1786_1_1542 e)

private theorem ec12990_1786_1_1864 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 294911998)) ec12990_1786_1_789) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1161 e ec12990_1786_1_789 Bool.true (nat_lit 294911998) (ec12990_1786_1_1862 e ec_h0)

private theorem ec12990_1786_1_1865 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_992 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_1023 ec12990_1786_1_992) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1155 e ec12990_1786_1_1023 ec12990_1786_1_992 Bool.false Bool.false (ec12990_1786_1_1863 e)

private theorem ec12990_1786_1_1866 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_975 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_797 ec12990_1786_1_975) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1155 e ec12990_1786_1_797 ec12990_1786_1_975 Bool.true Bool.false (ec12990_1786_1_1864 e ec_h0)

private theorem ec12990_1786_1_1867 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_716 ec12990_1786_1_842) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1861 e (ec12990_1786_1_1185 e ec_h0)

private theorem ec12990_1786_1_1868 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 499)) ec12990_1786_1_946) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1161 e ec12990_1786_1_946 Bool.true (nat_lit 499) (ec12990_1786_1_1867 e ec_h0)

private theorem ec12990_1786_1_1869 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_970 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_950 ec12990_1786_1_970) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1155 e ec12990_1786_1_950 ec12990_1786_1_970 Bool.true Bool.false (ec12990_1786_1_1868 e ec_h0)

private theorem ec12990_1786_1_1870 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_722 e) (ec12990_1786_1_705 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_623 ec12990_1786_1_853) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1626 e (ec12990_1786_1_1805 e)

private theorem ec12990_1786_1_1871 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_902 ec12990_1786_1_809) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1802 e (ec12990_1786_1_1651 e)

private theorem ec12990_1786_1_1872 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_885 ec12990_1786_1_889) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1754 e (ec12990_1786_1_1745 e)

private theorem ec12990_1786_1_1873 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_924 ec12990_1786_1_925) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1759 e ec_h0 (ec12990_1786_1_1760 e ec_h0)

private theorem ec12990_1786_1_1874 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_802 ec12990_1786_1_883) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1641 e ec_h0 (ec12990_1786_1_1822 e)

private theorem ec12990_1786_1_1875 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_1040 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_977 ec12990_1786_1_1040) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1126 e ec12990_1786_1_977 ec12990_1786_1_1040 Bool.true Bool.true (ec12990_1786_1_1874 e ec_h0)

private theorem ec12990_1786_1_1876 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_751 ec12990_1786_1_983) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1774 e (ec12990_1786_1_1756 e)

private theorem ec12990_1786_1_1877 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_1786_1_364 e) (ec12990_1786_1_341 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_830 ec12990_1786_1_606) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1827 e (ec12990_1786_1_1645 e)

private theorem ec12990_1786_1_1878 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_830 ec12990_1786_1_606) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1877 e (ec12990_1786_1_844 e ec_h0)

private theorem ec12990_1786_1_1879 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) ec12990_1786_1_1027 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_1011 ec12990_1786_1_1027) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1108 e ec12990_1786_1_1011 ec12990_1786_1_1027 Bool.false Bool.false (ec12990_1786_1_1876 e)

private theorem ec12990_1786_1_1880 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec12990_1786_1_926) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1161 e ec12990_1786_1_926 Bool.false (nat_lit 32767999) (ec12990_1786_1_1878 e ec_h0)

private theorem ec12990_1786_1_1881 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_1786_1_312 e) (ec12990_1786_1_349 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_689 ec12990_1786_1_790) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1549 e (ec12990_1786_1_1851 e)

private theorem ec12990_1786_1_1882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_689 ec12990_1786_1_790) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1881 e (ec12990_1786_1_390 e)

private theorem ec12990_1786_1_1883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_516 ec12990_1786_1_949) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1558 e (ec12990_1786_1_1853 e)

private theorem ec12990_1786_1_1884 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_1002 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_931 ec12990_1786_1_1002) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1155 e ec12990_1786_1_931 ec12990_1786_1_1002 Bool.false Bool.true (ec12990_1786_1_1880 e ec_h0)

private theorem ec12990_1786_1_1885 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_755 ec12990_1786_1_981) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1780 e (ec12990_1786_1_1784 e)

private theorem ec12990_1786_1_1886 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_879 ec12990_1786_1_813) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1836 e (ec12990_1786_1_1649 e ec_h0)

private theorem ec12990_1786_1_1887 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_911 ec12990_1786_1_811) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1636 e (ec12990_1786_1_1845 e)

private theorem ec12990_1786_1_1888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_882 ec12990_1786_1_936) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1847 e ec_h0 (ec12990_1786_1_1638 e ec_h0)

private theorem ec12990_1786_1_1889 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_991 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_989 ec12990_1786_1_991) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1155 e ec12990_1786_1_989 ec12990_1786_1_991 Bool.false Bool.false (ec12990_1786_1_1887 e)

private theorem ec12990_1786_1_1890 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_894 ec12990_1786_1_863) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1758 e (ec12990_1786_1_1809 e)

private theorem ec12990_1786_1_1891 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_876 ec12990_1786_1_986) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1389 e (ec12990_1786_1_1871 e)

private theorem ec12990_1786_1_1892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_1021 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_1024 ec12990_1786_1_1021) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1126 e ec12990_1786_1_1024 ec12990_1786_1_1021 Bool.false Bool.false (ec12990_1786_1_1891 e)

private theorem ec12990_1786_1_1893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_762 ec12990_1786_1_997) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1730 e (ec12990_1786_1_1829 e ec_h0)

private theorem ec12990_1786_1_1894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_962 ec12990_1786_1_1012) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1373 e ec_h0 (ec12990_1786_1_1873 e ec_h0)

private theorem ec12990_1786_1_1895 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_971 ec12990_1786_1_867) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1796 e (ec12990_1786_1_1797 e)

private theorem ec12990_1786_1_1896 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_937 ec12990_1786_1_964) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1711 e (ec12990_1786_1_1850 e)

private theorem ec12990_1786_1_1897 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_572 ec12990_1786_1_786) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1722 e (ec12990_1786_1_1860 e)

private theorem ec12990_1786_1_1898 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_856 ec12990_1786_1_980) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1522 e ec_h0 (ec12990_1786_1_1886 e ec_h0)

private theorem ec12990_1786_1_1899 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) ec12990_1786_1_1069 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_1018 ec12990_1786_1_1069) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1108 e ec12990_1786_1_1018 ec12990_1786_1_1069 Bool.true Bool.false (ec12990_1786_1_1898 e ec_h0)

private theorem ec12990_1786_1_1900 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_881 ec12990_1786_1_954) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1787 e ec_h0 (ec12990_1786_1_1856 e ec_h0)

private theorem ec12990_1786_1_1901 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_1033 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_1010 ec12990_1786_1_1033) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1155 e ec12990_1786_1_1010 ec12990_1786_1_1033 Bool.false Bool.true (ec12990_1786_1_1900 e ec_h0)

private theorem ec12990_1786_1_1902 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_797 ec12990_1786_1_975) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1866 e ec_h0 (ec12990_1786_1_1782 e ec_h0)

private theorem ec12990_1786_1_1903 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_1019 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_1013 ec12990_1786_1_1019) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1155 e ec12990_1786_1_1013 ec12990_1786_1_1019 Bool.true Bool.false (ec12990_1786_1_1902 e ec_h0)

private theorem ec12990_1786_1_1904 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_950 ec12990_1786_1_970) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1869 e ec_h0 (ec12990_1786_1_1790 e ec_h0)

private theorem ec12990_1786_1_1905 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_901 ec12990_1786_1_1017) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1719 e (ec12990_1786_1_1895 e)

private theorem ec12990_1786_1_1906 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_1077 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_1062 ec12990_1786_1_1077) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1155 e ec12990_1786_1_1062 ec12990_1786_1_1077 Bool.false Bool.false (ec12990_1786_1_1905 e)

private theorem ec12990_1786_1_1907 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_905 ec12990_1786_1_979) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1803 e ec_h0 (ec12990_1786_1_1883 e)

private theorem ec12990_1786_1_1908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_1087 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_1025 ec12990_1786_1_1087) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1126 e ec12990_1786_1_1025 ec12990_1786_1_1087 Bool.true Bool.false (ec12990_1786_1_1907 e ec_h0)

private theorem ec12990_1786_1_1909 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_551 ec12990_1786_1_907) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1726 e (ec12990_1786_1_1897 e)

private theorem ec12990_1786_1_1910 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_1067 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_956 ec12990_1786_1_1067) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1155 e ec12990_1786_1_956 ec12990_1786_1_1067 Bool.true Bool.false (ec12990_1786_1_1909 e)

private theorem ec12990_1786_1_1911 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_814 ec12990_1786_1_930) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1848 e ec_h0 (ec12990_1786_1_1882 e)

private theorem ec12990_1786_1_1912 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_870 ec12990_1786_1_1004) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1839 e (ec12990_1786_1_1888 e ec_h0)

private theorem ec12990_1786_1_1913 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_1023 ec12990_1786_1_992) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1865 e (ec12990_1786_1_1872 e)

private theorem ec12990_1786_1_1914 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_989 ec12990_1786_1_991) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1889 e (ec12990_1786_1_1890 e)

private theorem ec12990_1786_1_1915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_1011 ec12990_1786_1_1027) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1879 e (ec12990_1786_1_1896 e)

private theorem ec12990_1786_1_1916 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_1024 ec12990_1786_1_1021) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1892 e (ec12990_1786_1_1893 e ec_h0)

private theorem ec12990_1786_1_1917 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_847 ec12990_1786_1_994) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1820 e ec_h0 (ec12990_1786_1_1911 e ec_h0)

private theorem ec12990_1786_1_1918 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_1086 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_1028 ec12990_1786_1_1086) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1155 e ec12990_1786_1_1028 ec12990_1786_1_1086 Bool.true Bool.true (ec12990_1786_1_1917 e ec_h0)

private theorem ec12990_1786_1_1919 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_1018 ec12990_1786_1_1069) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1899 e ec_h0 (ec12990_1786_1_1894 e ec_h0)

private theorem ec12990_1786_1_1920 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) ec12990_1786_1_1094 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1104 e) (Nat.add ec12990_1786_1_1100 ec12990_1786_1_1094) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1108 e ec12990_1786_1_1100 ec12990_1786_1_1094 Bool.true Bool.true (ec12990_1786_1_1919 e ec_h0)

private theorem ec12990_1786_1_1921 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_977 ec12990_1786_1_1040) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1875 e ec_h0 (ec12990_1786_1_1912 e ec_h0)

private theorem ec12990_1786_1_1922 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_1092 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_1081 ec12990_1786_1_1092) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1126 e ec12990_1786_1_1081 ec12990_1786_1_1092 Bool.true Bool.true (ec12990_1786_1_1921 e ec_h0)

private theorem ec12990_1786_1_1923 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_1010 ec12990_1786_1_1033) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1901 e ec_h0 (ec12990_1786_1_1904 e ec_h0)

private theorem ec12990_1786_1_1924 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_1062 ec12990_1786_1_1077) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1906 e (ec12990_1786_1_1913 e)

private theorem ec12990_1786_1_1925 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_1025 ec12990_1786_1_1087) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1908 e ec_h0 (ec12990_1786_1_1916 e ec_h0)

private theorem ec12990_1786_1_1926 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_956 ec12990_1786_1_1067) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1910 e (ec12990_1786_1_1914 e)

private theorem ec12990_1786_1_1927 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) ec12990_1786_1_1166 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1123 e) (Nat.add ec12990_1786_1_1141 ec12990_1786_1_1166) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1126 e ec12990_1786_1_1141 ec12990_1786_1_1166 Bool.true Bool.true (ec12990_1786_1_1925 e ec_h0)

private theorem ec12990_1786_1_1928 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_1143 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_1085 ec12990_1786_1_1143) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1155 e ec12990_1786_1_1085 ec12990_1786_1_1143 Bool.true Bool.false (ec12990_1786_1_1926 e)

private theorem ec12990_1786_1_1929 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_1028 ec12990_1786_1_1086) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1918 e ec_h0 (ec12990_1786_1_1923 e ec_h0)

private theorem ec12990_1786_1_1930 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_1144 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_1142 ec12990_1786_1_1144) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_1786_1_1155 e ec12990_1786_1_1142 ec12990_1786_1_1144 Bool.true Bool.true (ec12990_1786_1_1929 e ec_h0)

private theorem ec12990_1786_1_1931 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_1085 ec12990_1786_1_1143) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1928 e (ec12990_1786_1_1924 e)

private theorem ec12990_1786_1_1932 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) ec12990_1786_1_1171 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_1786_1_1150 e) (Nat.add ec12990_1786_1_1169 ec12990_1786_1_1171) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_1786_1_1155 e ec12990_1786_1_1169 ec12990_1786_1_1171 Bool.true Bool.true (ec12990_1786_1_1931 e)

private theorem ec12990_1786_1_1933 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec12990_1786_1_709 e) (ec12990_1786_1_352 e)) → @LT.lt Real Real.instLT (ec12990_1786_1_352 e) (ec12990_1786_1_709 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec12990_1786_1_709 e) (ec12990_1786_1_352 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec12990_1786_1_709 e) (ec12990_1786_1_352 e) h

private theorem ec12990_1786_1_1934 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec12990_1786_1_709 e) (ec12990_1786_1_352 e)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_709 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec12990_1786_1_709 e) (ec12990_1786_1_352 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec12990_1786_1_352 e) (ec12990_1786_1_709 e) (ec12990_1786_1_1933 e h) (ec12990_1786_1_770 e ec_h0)

private theorem ec12990_1786_1_1935 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec12990_1786_1_709 e) (ec12990_1786_1_352 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_1786_1_108 e) (ec12990_1786_1_647 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_108 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_1786_1_647 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec12990_1786_1_709 e) (ec12990_1786_1_352 e))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec12990_1786_1_108 e) (ec12990_1786_1_647 e)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_352 e) (ec12990_1786_1_709 e) ((ec12990_1786_1_329 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec12990_1786_1_76 e) ec12990_1786_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 5))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_1786_1_28 e) (ec12990_1786_1_229 e ec_h0))) (ec12990_1786_1_1933 e h))

private theorem ec12990_1786_1_1936 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec12990_1786_1_709 e) (ec12990_1786_1_352 e)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec12990_1786_1_647 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec12990_1786_1_584 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec12990_1786_1_709 e) (ec12990_1786_1_352 e))) ↦ ec12990_1786_1_1204 e ec_h0 (ec12990_1786_1_1588 e (ec12990_1786_1_1927 e ec_h0 (ec12990_1786_1_1922 e ec_h0 (ec12990_1786_1_1126 e ec12990_1786_1_1060 ec12990_1786_1_1006 Bool.true Bool.true (ec12990_1786_1_1126 e ec12990_1786_1_953 ec12990_1786_1_998 Bool.false Bool.true (ec12990_1786_1_1132 e ec12990_1786_1_952 Bool.false (nat_lit 65535999) (ec12990_1786_1_1408 e (ec12990_1786_1_1935 e ec_h0 h))) (ec12990_1786_1_1777 e ec_h0 (ec12990_1786_1_1132 e ec12990_1786_1_848 Bool.true (nat_lit 65535999) (ec12990_1786_1_1433 e (ec12990_1786_1_1934 e ec_h0 h))))) (ec12990_1786_1_1747 e ec_h0 (ec12990_1786_1_1126 e ec12990_1786_1_843 ec12990_1786_1_816 Bool.true Bool.false (ec12990_1786_1_1132 e ec12990_1786_1_838 Bool.true (nat_lit 699) (ec12990_1786_1_1534 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec12990_1786_1_647 e) (ec12990_1786_1_52 e) (ec12990_1786_1_1205 e ec_h0 (ec12990_1786_1_1327 e (ec12990_1786_1_1824 e ec_h0 (ec12990_1786_1_1727 e ec_h0 (ec12990_1786_1_1052 e ec12990_1786_1_834 ec12990_1786_1_864 Bool.false Bool.true (ec12990_1786_1_1053 e ec12990_1786_1_831 Bool.false (nat_lit 65535999) (ec12990_1786_1_1256 e (ec12990_1786_1_1935 e ec_h0 h))) (ec12990_1786_1_1052 e ec12990_1786_1_695 ec12990_1786_1_615 Bool.true Bool.true (ec12990_1786_1_1053 e ec12990_1786_1_679 Bool.true (nat_lit 65535999) (ec12990_1786_1_1254 e (ec12990_1786_1_1934 e ec_h0 h))) (ec12990_1786_1_1448 e ec_h0)))))))))) (ec12990_1786_1_1702 e ec_h0)))))))

private theorem ec12990_1786_1_1937_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec12990_1786_1_709 e) (ec12990_1786_1_352 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec12990_1786_1_709 e) (ec12990_1786_1_352 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 21760664679276348857124679680) ec12990_1786_1_430 (ec12990_1786_1_1101 e) (Nat.add ec12990_1786_1_1146 ec12990_1786_1_1167) (ec12990_1786_1_1108 e ec12990_1786_1_1146 ec12990_1786_1_1167 Bool.true Bool.true (ec12990_1786_1_1108 e ec12990_1786_1_1066 ec12990_1786_1_1084 Bool.true Bool.false (ec12990_1786_1_1108 e ec12990_1786_1_940 ec12990_1786_1_1008 Bool.true Bool.true (ec12990_1786_1_1108 e ec12990_1786_1_906 ec12990_1786_1_477 Bool.false Bool.true (ec12990_1786_1_1109 e ec12990_1786_1_903 Bool.false (nat_lit 32767999) (ec12990_1786_1_1810 e (ec12990_1786_1_43 (nat_lit 2) (ec12990_1786_1_484 e) (ec12990_1786_1_28 e) (ec12990_1786_1_1183 e ec_h0) (ec12990_1786_1_1818 e (ec12990_1786_1_1932 e (ec12990_1786_1_1930 e ec_h0 (ec12990_1786_1_1155 e ec12990_1786_1_1057 ec12990_1786_1_1082 Bool.true Bool.true (ec12990_1786_1_1884 e ec_h0 (ec12990_1786_1_1155 e ec12990_1786_1_939 ec12990_1786_1_835 Bool.false Bool.true (ec12990_1786_1_1161 e ec12990_1786_1_938 Bool.false (nat_lit 32767999) (ec12990_1786_1_1870 e (ec12990_1786_1_1935 e ec_h0 h))) (ec12990_1786_1_1161 e ec12990_1786_1_829 Bool.true (nat_lit 32767999) (ec12990_1786_1_1826 e (ec12990_1786_1_1934 e ec_h0 h))))) (ec12990_1786_1_1903 e ec_h0 (ec12990_1786_1_1404 e ec_h0 (ec12990_1786_1_1161 e ec12990_1786_1_944 Bool.false (nat_lit 32767999) (ec12990_1786_1_1859 e (ec12990_1786_1_1936 e ec_h0 h)))))))))))) (ec12990_1786_1_1589 e)) (ec12990_1786_1_1885 e)) (ec12990_1786_1_1915 e)) (ec12990_1786_1_1920 e ec_h0 (ec12990_1786_1_1108 e ec12990_1786_1_1030 ec12990_1786_1_1034 Bool.true Bool.false (ec12990_1786_1_1108 e ec12990_1786_1_948 ec12990_1786_1_960 Bool.false Bool.true (ec12990_1786_1_1109 e ec12990_1786_1_943 Bool.false (nat_lit 32767999) (ec12990_1786_1_1598 e (ec12990_1786_1_1935 e ec_h0 h))) (ec12990_1786_1_1108 e ec12990_1786_1_837 ec12990_1786_1_769 Bool.true Bool.true (ec12990_1786_1_1109 e ec12990_1786_1_832 Bool.true (nat_lit 32767999) (ec12990_1786_1_1602 e (ec12990_1786_1_1934 e ec_h0 h))) (ec12990_1786_1_1779 e ec_h0))) (ec12990_1786_1_1849 e ec_h0 (ec12990_1786_1_1611 e ec_h0 (ec12990_1786_1_1109 e ec12990_1786_1_915 Bool.false (nat_lit 32767999) (ec12990_1786_1_1781 e (ec12990_1786_1_1936 e ec_h0 h)))))))) ((by decide +kernel))

end Demo

/-! ## Amplification -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_1937_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_1786_1_1937_oai
