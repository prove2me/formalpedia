-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ideal_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:47:17.924146+00:00
-- url     : https://prove2.me/submissions/671b6542-b2cb-4a33-80f6-39762658fbbc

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
import Definitions.hex_b1.hex_9e.Def_OAIQ840LP010
import Definitions.hex_d5.hex_7e.Def_OAIQ840LP012
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_2c.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_add
import Theorems.hex_70.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist
import Theorems.hex_46.hex_87.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM
import Theorems.hex_92.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP
import Theorems.hex_4b.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM
import Theorems.hex_de.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP
import Theorems.hex_d5.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE
import Theorems.hex_c7.hex_a6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT
import Theorems.hex_7b.hex_0a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish
import Theorems.hex_a6.hex_ca.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full
import Theorems.hex_33.hex_46.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul
import Theorems.hex_be.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM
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
import Theorems.hex_4c.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe
import Theorems.hex_76.hex_22.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe
import Theorems.hex_05.hex_5e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe
import Theorems.hex_39.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken
import Theorems.hex_aa.hex_6f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2
import Theorems.hex_94.hex_cc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower
import Theorems.hex_72.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_right
import Theorems.hex_ce.hex_47.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule
import Theorems.hex_1b.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_10.hex_80.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_43.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven
import Theorems.hex_83.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7d.hex_26.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_e4.hex_c8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe
import Theorems.hex_ec.hex_55.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_skipGuard
import Theorems.hex_1b.hex_15.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_splitGuard
import Theorems.hex_68.hex_6c.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_demo_obstruction
import Theorems.hex_4e.hex_ad.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_dye_le
import Theorems.hex_25.hex_0f.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale
import Theorems.hex_aa.hex_f3.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ell_le_cap
import Theorems.hex_66.hex_2d.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_s_le_ell

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

local prefix:75 "-ₗ " => RealTerm.neg

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem inv (x : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale x⁻¹ 1 s d n := by
  unfold Scale at *
  rw [h]
  cases s <;> simp [sgn]

theorem Kinv (b : Bool) (d : Nat) :
    K b 1 d = -ₗ (K b d 1) := by simp [K, L_eq, RealTerm.neg, neg_div]

end Scale

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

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
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Actions
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Actions on rows, path expansions

The two criteria compose: good behavior reads evaluation rows across
a chain of gates; terminal behavior uses products of kernels.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open scoped Matrix Kronecker

variable {S B U V T : Type}

/-! ## Moves and play -/

namespace Plays
variable {R : Type} [Semiring R] [Fintype V]
variable {A : Matrix (S × V) (S × U) R}
  {i j : S} {x : V → R} {y : U → R}

theorem one [DecidableEq (S × V)] (i : S) (x : V → R) :
    Plays 1 i x i x := by
  classical
  intro k u
  by_cases e : i = k <;>
    simp [Matrix.one_apply, e]

theorem coeff [DecidableEq S] (h : Plays A i x j y) (k : S) (u : U) :
    ∑ v, x v * A (i, v) (k, u) = if j = k then y u else 0 := by
  by_cases e : j = k <;> simpa only [e, ite_true, if_true, ite_false, if_false] using h k u

theorem mul [Fintype S] [Fintype U]
    {D : Matrix (S × U) (S × T) R} {k : S} {z : T → R}
    (h : Plays A i x j y) (g : Plays D j y k z) :
    Plays (A * D) i x k z := by
  classical
  intro l t
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  simp only [← mul_assoc, ← Finset.sum_mul, h.coeff, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, if_true] using g l t

end Plays

/-! ## Monomial exponents -/

/-! ## Common kernels

For a family of expansions (e.g., one in each block of a block diagonal
matrix), we may need a *common* set of kernel polynomials. We package
these separately from the sector witnesses.
-/

/-! ## Kernel chains -/

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Tensor_Sensor_Game
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Single-gate arithmetic sensor interface

Finite, explicit, game-like variant of P1 §S. A game consists of a `defeated`
predicate on gates (of arbitrary finite sizes) satisfying some closure rules.
The sensor principle is the existence of such a predicate capturing cheap cell sums
yet incompatible with approximating a target.

This formulation avoids global recursion and any need to enumerate all branches or
manage angular limits. A game handles data at every place. Transfer can be invoked
on the fly; stop gauges are just another free move.

* The gate coefficients range over characteristic-zero fields.
* `defeated t r M`: think of `t ∈ [0,1]` as transfer budget **already spent**,
  and `r` an absolute rank tolerance. Larger `t, r` make this a stronger proposition.
* `step` is the paid move; to defeat an algebraic gate it suffices to come close
  (at enough embeddings, possibly to different precisions) to gates at those places
  known defeated.
* Heights and precisions use **natural logs**.
* Sizes of raw ports, norms of gauges, number of possible continuations and algebraic degrees
  don't enter the cost.

There is deliberately no rule about individual prices, asymptotic ensembles or powers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

open MatrixApprox Arith Arith.Emb

namespace Game
variable {L cost L' cost' : ℝ} (G : Game L cost) {p q : Ports} {t t' r r' d : ℝ}

variable {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] {M X : Gate p K}

section
variable {G}

theorem defeated.restrict (h : G.defeated t r M) (g : Restr p q K) :
    G.defeated t r (g.act M) :=
  G.restrict g h

end

open MvPolynomial

end Game

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiler interface

A version of the polynomial good and terminal operations, for the
single-gate version of the sensor principle. Criteria involve ordinary
finite samples: separation is measured by an interpolation bound;
packing by a plane covering bound. No regularity assumption on the
samples (in particular, no terminal packing grids) is needed.

Use `Strategy` like a `Game`; it suffices that terminal and good
witnesses appear in any state/memory dimensions. To absorb low-rank
corrections: see `Game.defeated.near`. Terminal witnesses themselves
allow no error; to pay for tiny perturbations one may of course
propagate them back to the stopping node that charges precision.

Additional API for `Game`, with transparent `lost` (input is just a
matrix; ports inferred).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open MatrixApprox
open Tensor.Sensor
open scoped Kronecker

namespace Tensor.Sensor.Game

variable {l cost t r : ℝ} {G : Game l cost}
  {A W C B A' W' C' B' : Type}
  [Fintype A] [Fintype W] [Fintype C] [Fintype B]
  [Fintype A'] [Fintype W'] [Fintype C'] [Fintype B']
  {K : Type} [Field K] [CharZero K]
  {M : Matrix (C × B) (A × W) K}

namespace lost

theorem transform (h : G.lost t r M)
    (c : Matrix C' C K) (b : Matrix B' B K)
    (a : Matrix A A' K) (w : Matrix W W' K) :
    G.lost t r ((c ⊗ₖ b) * M * (a ⊗ₖ w)) :=
  defeated.restrict (q := ⟨A',W',C',B'⟩) h ⟨a,w,c,b⟩

end lost
end Tensor.Sensor.Game

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary matrix-approximation lemmas

See `Near.mul` for a product rule that only needs norm bounds on
one side of both approximations, e.g., `A` and `B` but not `A'` or `B'`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}

section small

variable [NormedField K]

namespace MatSmall

theorem mono (h : MatSmall a A) (hab : a ≤ b) : MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)

theorem zero : MatSmall a (0 : Matrix m n K) := by
  intro i j; simpa using (Real.exp_pos a).le

theorem neg (h : MatSmall a A) : MatSmall a (-A) := by
  intro i j; simpa using h i j

theorem mul [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a+b + log (Fintype.card n)) (A*B) := by
  intro i j; rw [Matrix.mul_apply]
  exact norm_sum_le_exp (fun k => norm_mul_le_exp (h i k) (h' k j))

theorem one [DecidableEq m] : MatSmall 0 (1 : Matrix m m K) := by
  intro i j; rw [one_apply]; split <;> simp

end MatSmall
end small

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Machine
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instGroup _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instInv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instMul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instOne _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.aff_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_fst _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.perm_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_perm _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_jump _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Control.push_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_inv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_mul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.mat_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.perm_inv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.perm_mul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.perm_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.aux_form _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_aux _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_tag _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.twist_id _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.worn_id _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PolyAction.affMat_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix
open Real (exp)
open PolyAction

namespace Layout

variable (e : Layout)

variable {e} {R : Type}

variable (e)

variable {e}

variable [CommRing R]

/-! ### Instantiation and polynomial presentation -/

variable (e)

variable {e}

/-! ### Some basic API -/

lemma signed_mulVec {I J : Type*} [Fintype J] (b : Bool)
    (A : Matrix I J R) (x : J → R) :
    signed b (A *ᵥ x) = A *ᵥ signed b x := by
  cases b <;> simp [mulVec_neg]

namespace Machine

section
omit [CommRing R]

variable (m : e.Machine R) (b : Bool) (i : e.Sector)

lemma pulsePerm_u : (m.pulsePerm b i).1.u =
    i.1.u + signed b ((m.handle false i.2)⁻¹.val *ᵥ m.tagLabel i.1.tag) := rfl

@[simp] lemma position_pulsePerm :
    m.position false (m.pulsePerm b i) = m.position false i + signed b (m.tagLabel i.1.tag) := by
  simp [position, pulsePerm_u, mulVec_add, signed_mulVec, mulVec_mulVec]

lemma pulsePerm_cancel : m.pulsePerm true (m.pulsePerm false i) = i :=
  (m.pulsePerm false).symm_apply_apply i

end

variable (m : e.Machine R)

lemma run_cons (a : e.Inst) (l : List e.Inst) : m.run (a :: l) = m.op a * m.run l := rfl

lemma run_append (l l' : List e.Inst) : m.run (l ++ l') = m.run l * m.run l' := by
  simp [run]

end Machine

end Layout
end OAI.NumberTheory.Transcendence.Mobile
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Coords
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.mat_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.run_nil _root_.OAI.NumberTheory.Transcendence.PolyAction.affMat_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinates and monomial evaluation

Basic conversions between polynomials of total degree ≤ d and coordinate vectors
indexed by `Mon σ d`; evaluation on these vectors is dot product with `evalVec d x`.

We include the option-variable description useful for homogenization and for the
monomial count.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type*} {d : ℕ}

variable {R S : Type*}

section

variable [CommMonoid R] [CommMonoid S]

lemma evalVec_prod [Fintype σ] (x : σ → R) (m : Mon σ d) :
    evalVec d x m = ∏ i, x i ^ m.val i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

end

open MvPolynomial

variable [CommSemiring R] [CommSemiring S]

lemma coeffVec_apply (m : Mon σ d) (p : MvPolynomial σ R) : coeffVec d p m = coeff m.val p :=
  rfl

variable [Finite σ]

lemma fromCoeffs_apply (c : Mon σ d → R) :
    fromCoeffs c = ∑ m, monomial m.val (c m) :=
  rfl

lemma totalDegree_fromCoeffs (c : Mon σ d → R) :
    (fromCoeffs c).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans m.le

@[simp] lemma coeffVec_fromCoeffs (c : Mon σ d → R) : coeffVec d (fromCoeffs c) = c := by
  classical
  funext m
  simp [coeffVec_apply, fromCoeffs_apply, coeff_sum_apply, Mon.val_injective.eq_iff]

lemma eval₂Hom_fromCoeffs (f : R →+* S) (x : σ → S) (c : Mon σ d → R) :
    eval₂Hom f x (fromCoeffs c) = (fun m => f (c m)) ⬝ᵥ evalVec d x := by
  simp only [fromCoeffs_apply, map_sum, eval₂Hom_monomial, dotProduct, evalVec]

lemma eval_fromCoeffs (x : σ → R) (c : Mon σ d → R) :
    eval x (fromCoeffs c) = c ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (.id R) x c

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition of polynomial substitutions

Generic composition and evaluation laws, under a closure condition `ClosedOn` checking
support containment in a chosen monomial list. Their affine specializations on the
monomials of degree `≤ d` have no side conditions.

Also weight estimates for supports, including the following flag preservation. Given
weights per variable, if nonzero entries in the affine map entail input weight ≤
output weight (taking input weight zero for translations), then nonzero entries of
its monomial substitution matrix also entail input weight ≤ output weight (for
additive weights on monomials).

`AGL.sym` is the representation of the affine group on monomial values.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}

section

variable [CommMonoid R] [CommMonoid S]

lemma monoEval_add (m n : σ →₀ ℕ) (x : σ → R) :
    monoEval (m + n) x = monoEval m x * monoEval n x := by
  unfold monoEval
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

end

open MvPolynomial
open scoped Matrix

variable [CommSemiring R] [CommSemiring S]

section subMat

variable (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R)

variable {out inp f}

variable [Fintype J]

lemma ClosedOn.sum_monomial (h : ClosedOn out inp f) (hi : Function.Injective inp) (i : I) :
    ∑ j, monomial (inp j) (subMat out inp f i j) = monoEval (out i) f :=
  sum_monomial_coeff_on inp hi _ (h i)

lemma map_subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (φ : R →+* S) (x : σ → S) :
    (subMat out inp f).map φ *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval₂Hom φ x (f k)) := by
  funext i
  rw [← map_monoEval, ← h.sum_monomial hi i, map_sum]
  simp_rw [eval₂Hom_monomial]
  rfl

lemma subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (x : σ → R) :
    subMat out inp f *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval x (f k)) :=
  map_subMat_mulVec_monoEval hi h (.id R) x

end subMat

section affine

variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)

lemma eval_affine (x : σ → R) (i : τ) :
    eval x (affine M b i) = (M *ᵥ x + b) i :=
  eval₂Hom_affine M b (.id R) x i

end affine

section affMat

variable [Fintype σ] (d : ℕ) (M : Matrix τ σ R) (b : τ → R)

lemma affMat_mulVec_evalVec (x : σ → R) :
    affMat d M b *ᵥ evalVec d x = evalVec d (M *ᵥ x + b) := by
  have h := subMat_mulVec_monoEval Mon.val_injective (closedOn_affine d M b) x
  simp_rw [eval_affine] at h
  exact h

lemma fromCoeffs_affMat (m : Mon τ d) :
    fromCoeffs (affMat d M b m) = monoEval m.val (affine M b) :=
  (closedOn_affine d M b).sum_monomial Mon.val_injective m

end affMat

end OAI.NumberTheory.Transcendence.PolyAction

/-!
## Affine group on monomials

The representation on monomial evaluations and its polynomial formula.
In positive characteristic, still uses ordinary monomials (do not identify
it with a symmetrized tensor power via division).
-/
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Span
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.PolyAction.affMat_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spanning by evaluations

Qualitative interpolation: monomial evaluation vectors span their ambient coordinate
space when the field has enough points. More generally the inputs to evaluation
can vary over large subsets and a principal open can be imposed, with a direct bound
on field size (useful over finite fields).

Also, for any nonempty set of points, vanishing there in degree `≤ d` can be tested
on `#(Mon σ d)` points.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial

variable {K : Type*} [Field K]

/-- Vanishing on point set proves coefficient vanishing up to degree `d` if and only if
evaluations there span; here is one implication. -/
lemma span_evalVec_of_test {σ : Type*} [Finite σ] (s : Set (σ → K)) (d : ℕ)
    (h : ∀ p : MvPolynomial σ K, p.totalDegree ≤ d → (∀ x ∈ s, eval x p = 0) → p = 0) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  classical
  by_contra hn
  obtain ⟨f, hf, hmf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  obtain ⟨v, rfl⟩ := (dotProductEquiv K (Mon σ d)).surjective f
  have hp := h (fromCoeffs v) (totalDegree_fromCoeffs v) (by
    intro x hx
    rw [eval_fromCoeffs, ← Submodule.mem_bot K, ← hmf]
    exact ⟨evalVec d x, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩)
  have hv : v = 0 := by
    rw [← coeffVec_fromCoeffs v, hp, map_zero]
  exact hf (by rw [hv, map_zero])

variable {σ : Type*} [Finite σ] {d : ℕ}

/-- General version of evaluation spanning for grids with an open condition. -/
lemma span_evalVec_grid (s : Set (σ → K)) (grid : σ → Finset K)
    (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : ∀ i, degreeOf i p + d < (grid i).card)
    (hs : ∀ x, (∀ i, x i ∈ grid i) → eval x p ≠ 0 → x ∈ s) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  apply span_evalVec_of_test
  intro q hq hv
  have h : p * q = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ grid
    · intro i
      apply lt_of_le_of_lt _ (hd i)
      exact (degreeOf_mul_le _ _ _).trans
        (Nat.add_le_add_left ((degreeOf_le_totalDegree q i).trans hq) _)
    · intro x hx
      rw [map_mul]
      by_cases hz : eval x p = 0
      · rw [hz, zero_mul]
      rw [hv x (hs x hx hz), mul_zero]
  exact (mul_eq_zero.mp h).resolve_left hp

/-- Evaluation vectors on the complement of `p = 0` span, provided the field has more
than `p.totalDegree + d` elements. -/
lemma span_evalVec_open (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : Infinite K ∨ p.totalDegree + d < Nat.card K) :
    Submodule.span K (evalVec d '' {x : σ → K | eval x p ≠ 0}) = ⊤ := by
  have hgrid : ∃ grid : Finset K, p.totalDegree + d < grid.card := by
    rcases finite_or_infinite K with h | h
    · let _ := Fintype.ofFinite K
      exact ⟨Finset.univ, by
        simpa only [Finset.card_univ, Nat.card_eq_fintype_card]
          using hd.resolve_left (not_infinite_iff_finite.mpr h)⟩
    · obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K (p.totalDegree + d + 1)
      exact ⟨s, by rw [hs]; exact Nat.lt_succ_self _⟩
  obtain ⟨grid, hgrid⟩ := hgrid
  exact span_evalVec_grid _ (fun _ => grid) p hp
    (fun i => lt_of_le_of_lt (Nat.add_le_add_right (degreeOf_le_totalDegree p i) _) hgrid)
    (fun _ _ hx => hx)

/-- Most common evaluation spanning case. -/
lemma span_evalVec [Infinite K] (d : ℕ) :
    Submodule.span K (Set.range (fun x : σ → K => evalVec d x)) = ⊤ := by
  simpa using span_evalVec_open (d := d) (1 : MvPolynomial σ K) one_ne_zero
    (Or.inl inferInstance)

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Algebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_perm _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_jump _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.aux_form _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_aux _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_tag _root_.OAI.NumberTheory.Transcendence.Mobile.family_label
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebra for mobile sensors

This file provides:
* blocks of matrices with pair indices; composition of matrices
  routed along a permutation on the first index
* the action of our instruction blocks on evaluation vectors
* functoriality of arithmetic programs under change of ring
* the gauge group and its action on programs
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction

variable {R K : Type}

section Blocks
variable {I J L S U V W : Type}

section
variable [Semiring R]

lemma blk_kronecker (A : Matrix I J R) (B : Matrix V U R) (i j) :
    blk (A ⊗ₖ B) i j = A i j • B := rfl

variable [DecidableEq S]

lemma kron_as_routed (A : Matrix V U R) :
    (1 : Matrix S S R) ⊗ₖ A = routed 1 (fun _ => A) := by
  apply blk_ext; intro i j
  rw [blk_kronecker, blk_routed]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

variable [Fintype S] [Fintype V]

lemma blk_routed_mul
    (p : Equiv.Perm S) (A : S → Matrix W V R)
    (B : Matrix (S × V) (J × U) R) (i j) :
    blk (routed p A * B) (p i) j = A i * blk B i j := by
  simp [blk_mul, blk_routed, ite_hMul]

end
end Blocks

variable {e : Layout} [CommRing R]

lemma evalVec_ext {σ I : Type} [Fintype σ] {d : ℕ} [Field K] [Infinite K]
    {A B : Matrix I (Mon σ d) K}
    (h : ∀ x, A *ᵥ evalVec d x = B *ᵥ evalVec d x) : A = B := by
  classical
  apply Matrix.toLin'.injective
  apply LinearMap.ext_on (span_evalVec d)
  rintro _ ⟨x, rfl⟩
  exact h x

lemma point_ext {I : Type} [Field K] [Infinite K] {A B : Matrix I e.MonIdx K}
    (h : ∀ z μ, A *ᵥ point z μ = B *ᵥ point z μ) : A = B := by
  apply evalVec_ext; intro x
  rw [← Sum.elim_comp_inl_inr x]
  exact h _ _

lemma read_point (M : Matrix e.Memory e.B R) (b : e.Memory → R) (z μ) :
    readMat M b *ᵥ point z μ = point z (μ + (M *ᵥ z + b)) := by
  rw [readMat, point, point, affMat_mulVec_evalVec]
  simp [fromBlocks_mulVec, ← Sum.elim_add_add, add_comm, add_left_comm]

lemma write_point (P : Matrix e.B e.B R) (z μ) :
    writeMat P *ᵥ point z μ = point (z + P *ᵥ (μ ∘ Sum.inr)) μ := by
  simp [writeMat, point, affMat_mulVec_evalVec, fromBlocks_mulVec, fromCols_mulVec]

lemma shift_point (b : e.B → R) (z μ) :
    shiftMat b *ᵥ point z μ = point (z + b) μ := by
  simp [shiftMat, point, affMat_mulVec_evalVec, ← Sum.elim_add_add]

lemma register_point (T : Matrix e.B e.B R) (z μ) :
    registerMat e T *ᵥ point z μ = point (T *ᵥ z) μ := by
  simp [registerMat, point, affMat_mulVec_evalVec, fromBlocks_mulVec]

lemma Machine.scanM_mulVec (m : e.Machine R) (b a) (z : e.B → R) :
    m.scanM b a *ᵥ z = (e.n * z m.r) • m.ctl.speed b a := by
  funext i
  simp [scanM, mulVec, dotProduct, ite_mul]
  ring

lemma Machine.scan_point (m : e.Machine R) (b a s z μ) :
    m.scanMat b a s *ᵥ point z μ =
      point z (μ + (e.n * z m.r + m.scanCarry b a s) • m.ctl.speed b a) := by
  rw [scanMat, read_point, scanM_mulVec, add_smul]

/-! ## Change of rings -/

/-! ## Gauge group

Permutations of sectors with affine changes on the mobile register.
-/

lemma reg_apply (f : AGL e.B R) :
    reg f = affMat e.deg (fromBlocks f.lin.val 0 0 1) (Sum.elim f.offset 0) := rfl

lemma reg_point (f : AGL e.B R) (z μ) :
    reg f *ᵥ point z μ = point (f.act z) μ := by
  simp [reg_apply, point, affMat_mulVec_evalVec, fromBlocks_mulVec, ← Sum.elim_add_add, AGL.act]

namespace Gauge

variable (g h : e.Gauge R)

lemma mat_def : g.mat = routed g.perm (fun s => reg (g.aff s)) := rfl

end Gauge

section Twist

variable (g h : e.Gauge R) (A : e.FullMat R)

lemma blk_twist (s t) :
    blk (twist g h A) (g.perm s) (h.perm t) =
      reg (g.aff s) * blk A s t * reg (h.aff t)⁻¹ := by
  simp [twist, Gauge.mat_def, blk_mul_routed, blk_routed_mul]

end Twist

/-! ## Remarks

Exact reindexing along a match of handles, optionally with a change of
de Rham gauge. Used also as the first step of approximate comparisons.
-/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Carry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instGroup _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instInv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instMul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instOne _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.aff_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_fst _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.change_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Alignment.perm_dress _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_perm _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_jump _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Control.push_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_inv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_mul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.aff_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.mat_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.perm_inv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.perm_mul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.perm_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.aux_form _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_aux _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_tag _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.twist_id _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.worn_id _root_.OAI.NumberTheory.Transcendence.Mobile.family_label
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Carries

Recipes use lifts of residue classes modulo the level `n`. If a
coordinate changes by a short amount, its least nonnegative lift
will usually change by that amount; below we make this quantitative
by an elementary summation along a permutation. We also use a faster
sawtooth to trade off frequency of exceptions for smaller amplitude.
This requires no extra arithmetic on the level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

/-! ## Vector estimates and lifts of labels -/

open Matrix
open Real (exp log)
open MatrixApprox

variable {B : Type} {r s : ℝ}

namespace VecSmall

variable {K : Type} [NormedField K] {x y : B → K}

lemma zero : VecSmall r (0 : B → K) := by
  intro i
  simpa using (Real.exp_pos r).le

end VecSmall

namespace GLBound

variable [Fintype B] [DecidableEq B]

section
variable {R : Type} [CommRing R] [Norm R] {g : GL B R}

lemma inv (h : GLBound r g) : GLBound r g⁻¹ := ⟨h.2, by rw [inv_inv]; exact h.1⟩

lemma mono (h : GLBound r g) (hrs : r ≤ s) : GLBound s g :=
  ⟨fun i j => (h.1 i j).trans (Real.exp_le_exp.mpr hrs),
   fun i j => (h.2 i j).trans (Real.exp_le_exp.mpr hrs)⟩

end

end GLBound

section Reduce
variable (n : ℕ) (x y : B → ℤ)

lemma reduce_add : reduce n (x+y) = reduce n x + reduce n y := by ext; simp [reduce]

lemma reduce_gsmul [Fintype B] [DecidableEq B] (g : GL B ℤ) :
    reduce n (g • x) = glCast (ZMod n) g • reduce n x := by
  funext i
  exact RingHom.map_mulVec (Int.castRingHom _) g.val x i

open Layout

end Reduce

namespace Layout

variable {n : ℕ}

variable [NeZero n]

variable {e : Layout}

/-- Read formula relative to a chosen lift, phrased with the sum point. -/
lemma scan_read (m : e.Machine ℂ) (b a) {P : GL e.B ℂ}
    (h : ∀ y : e.B → ℂ, (P • y) m.r = y m.r) {t : e.Sector} {x : e.B → ℤ}
    (hx : reduce e.n x = m.position true t) (z : e.B → ℂ) :
    e.n * z m.r + m.scanCarry b a t =
      (e.n : ℂ) * (SumPoint P e.n z x m.r +
        (excess e.n x m.r - (t.1.guess b a).val)) := by
  have hz : (P⁻¹ • z) m.r = z m.r := by rw [← h (P⁻¹ • z), smul_inv_smul]
  rw [Machine.scanCarry, SumPoint, Pi.add_apply, ← gsmul, hz,
    cast_excess, hx]
  have he : (e.n : ℂ) * frac e.n (vals (m.position true t)) m.r =
      ((m.position true t m.r).val : ℂ) := by
    rw [cast_mul_frac, vals, Int.cast_natCast]
  rw [← he]
  ring

/-- Sum point in terms of the GL action. -/
lemma sumPoint_def [Fintype B] [DecidableEq B] (P : GL B ℂ) (l : ℕ) (z x) :
    SumPoint P l z x = P⁻¹ • z + frac l x := rfl

lemma sumPoint_action (w : e.WorldData) (v) (T : GL e.B ℤ) (z x) :
    SumPoint (w.P (!v)) e.n (w.action v T • z) (T • x) =
      glCast ℂ T • SumPoint (w.P v) e.n z x := by
  simp [sumPoint_def, World.action, mul_smul, frac_gsmul, smul_add]

end Layout

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Clock
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)
open MatrixApprox

variable {e : Layout}

variable {w : e.WorldData} {R : ℝ}

namespace Gauge.Tame
variable {K : Type} [NormedField K] {g h : e.Gauge K} {r q : ℝ}

lemma inv (hg : g.Tame r) : g⁻¹.Tame r where
  linear s := (hg.linear _).inv
  offset s := hg.offsetInv _
  offsetInv s := by rw [Gauge.aff_inv, inv_inv]; exact hg.offset _

end Gauge.Tame

/-! ## Flat coordinates (for terminal play)

With localized moves and a given lift of each sample label, make a
different change of gauge using the net. Move blocks become scalar,
and the remaining blocks are described using frames, carries,
guesses, and the sum points.
-/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_MvPolynomial_Norm
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# ℓ¹ norm of a multivariate polynomial

* `open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm` puts the norm `∑ d, ‖coeff d p‖` on polynomials
  over a (semi)normed commutative ring.
* `MvPolynomial.l1 v r` is the ring seminorm `∑ d, v (coeff d p) * r^d` for any seminorm `v`
  on coefficients and nonnegative polyradius `r`.

Tip: when using nested polynomial rings, `set_option maxSynthPendingDepth 4` (or larger as
needed) helps avoid mysterious unification failures from nested typeclass synthesis
(polynomial types have instance parameters).
-/

section

noncomputable section

open scoped NNReal

namespace MvPolynomial

variable {σ R : Type*}

section Radius

variable (r : σ → ℝ≥0)

lemma radiusWeight_const (c : ℝ≥0) (d : σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..

end Radius

section Weighted

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)

lemma l1_apply_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) :
    l1 v r p = ∑ d ∈ s, v (coeff d p) * radiusWeight r d := by
  rw [l1_apply]
  refine Finset.sum_subset h fun d _ hd => ?_
  simp [not_not.mp (mt mem_support_iff.mpr hd)]

end Weighted

end MvPolynomial

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace MvPolynomial

variable {σ R : Type*} [SeminormedCommRing R]

lemma norm_eq_l1 (p : MvPolynomial σ R) :
    ‖p‖ = l1 (SeminormedRing.toRingSeminorm R) 1 p := rfl

@[simp]
lemma norm_monomial (d : σ →₀ ℕ) (a : R) : ‖monomial d a‖ = ‖a‖ := by
  simp only [norm_eq_l1, l1_monomial, radiusWeight_one, mul_one,
    SeminormedRing.toRingSeminorm_apply]

@[simp]
lemma norm_C (a : R) : ‖(C a : MvPolynomial σ R)‖ = ‖a‖ :=
  norm_monomial 0 a

@[simp]
lemma norm_X [NormOneClass R] (i : σ) : ‖(X i : MvPolynomial σ R)‖ = 1 :=
  (norm_monomial (Finsupp.single i 1) (1 : R)).trans norm_one

end MvPolynomial

namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm

open MvPolynomial

variable {σ R : Type*}

variable [SeminormedCommRing R]

scoped instance instNormOneClassMvPolynomial_solutions [NormOneClass R] : NormOneClass (MvPolynomial σ R) where
  norm_one := (norm_C (σ := σ) (1 : R)).trans norm_one

end OAI.NumberTheory.Transcendence.MvPolynomialNorm
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Bounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on substitution matrices

A general rule transports additive and (graded) multiplicative bounds. Consequences
include coefficient ring degree bounds and ultrametric bounds. We also give norm
bounds, via weighted ℓ¹ as well as the scoped norm instance; these bound even sums
of norms on a row.

For perturbation bounds, we include general Lipschitz estimates in `MvPolynomial`.
These compare evaluations with the variables perturbed, paying an extra factor of
the degree. In the matrix case this gives estimates for perturbing the affine
coefficients (or a general substitution).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial
open scoped MvPolynomialNorm

variable {σ τ υ I J : Type*} {R : Type*} {d : ℕ} {B : ℝ}

section Graded

variable [CommSemiring R]

lemma coeff_monoEval_graded (P : (τ →₀ ℕ) → R → Prop)
    (zero : ∀ m, P m 0) (one : P 0 1)
    (add : ∀ {m a b}, P m a → P m b → P m (a + b))
    (mul : ∀ {m n a b}, P m a → P n b → P (m + n) (a * b))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, P (Finsupp.single i 1) (coeff n (f i)))
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) : P m (coeff n (monoEval m f)) := by
  classical
  induction m using Finsupp.induction_single_one generalizing n with
  | zero =>
    rw [monoEval_zero, coeff_one_apply]
    split
    · exact one
    · exact zero _
  | step m i ih =>
    rw [monoEval_add, monoEval_single, pow_one, coeff_mul_apply]
    exact Finset.sum_induction _ _ (fun _ _ => add) (zero _) (fun _ _ => mul (ih _) (hf _ _))

lemma coeff_affine_prop [Fintype σ] (P : R → Prop) (zero : P 0)
    {M : Matrix τ σ R} {b : τ → R} {i : τ}
    (hM : ∀ j, P (M i j)) (hb : P (b i)) (n : σ →₀ ℕ) :
    P (coeff n (affine M b i)) := by
  by_cases h : coeff n (affine M b i) = 0
  · rwa [h]
  rcases (mem_support_affine ..).mp (mem_support_iff.mpr h) with ⟨j, rfl, -⟩|⟨rfl, -⟩
  · simpa using hM j
  · simpa using hb

end Graded

section Seminorm

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] {v : F}

lemma seminorm_coeff_monoEval_nonarch_le (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 0 ≤ B) {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, v (coeff n (f i)) ≤ B)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    v (coeff n (monoEval m f)) ≤ B ^ m.degree :=
  coeff_monoEval_graded (fun m a => v a ≤ B ^ m.degree)
    (fun _ => by rw [map_zero]; exact pow_nonneg hB _)
    (by simpa)
    (fun ha hb => (h ..).trans (max_le ha hb))
    (fun ha hb => by
      rw [map_add, pow_add]
      exact (map_mul_le_mul ..).trans (mul_le_mul ha hb (apply_nonneg ..) (pow_nonneg hB _)))
    (fun i n => by simpa using hf i n) m n

lemma seminorm_affMat_nonarch_le [Fintype σ] (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 1 ≤ B) {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, v (M i j) ≤ B) (hb : ∀ i, v (b i) ≤ B)
    (m : Mon τ d) (n : Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (seminorm_coeff_monoEval_nonarch_le h h1 (zero_le_one.trans hB)
    (fun i => coeff_affine_prop (v · ≤ B) (by rw [map_zero]; positivity) (hM i) (hb i))
    m.val n.val).trans (pow_le_pow_right₀ hB m.le)

open scoped NNReal

lemma l1_eq_sum_on (v : F) (r : σ → ℝ≥0) [Fintype I]
    (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    l1 v r p = ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) := by
  let e : I ↪ (σ →₀ ℕ) := ⟨idx, hi⟩
  have h : p.support ⊆ Finset.univ.map e := by
    intro m hm
    obtain ⟨i, rfl⟩ := hp m hm
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [l1_apply_of_support_subset v r h, Finset.sum_map]
  rfl

lemma l1_affine (v : F) (r : σ → ℝ≥0) [Fintype σ]
    (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    l1 v r (affine M b i) = (∑ j, v (M i j) * r j) + v (b i) := by
  let idx (x : Option σ) : σ →₀ ℕ := x.elim 0 (Finsupp.single · 1)
  have hi : Function.Injective idx := by
    rintro (_|x) (_|y) h
    · rfl
    · simpa [idx] using h.symm
    · simp [idx] at h
    · exact congrArg some ((Finsupp.single_left_injective (one_ne_zero (α := ℕ))) h)
  rw [l1_eq_sum_on v r idx hi, Fintype.sum_option, add_comm]
  · simp [idx]
  · intro m hm
    rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩
    · exact ⟨some j, rfl⟩
    · exact ⟨none, rfl⟩

lemma seminorm_monoEval_le (h1 : v 1 ≤ 1)
    {a : σ → R} {r : σ → ℝ≥0} (ha : ∀ i, v (a i) ≤ r i)
    (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ radiusWeight r m := by
  induction m using Finsupp.induction_single_one with
  | zero => simpa
  | step m i ih =>
    rw [monoEval_add, monoEval_single, radiusWeight_add, radiusWeight_single, pow_one, pow_one]
    exact (map_mul_le_mul ..).trans (mul_le_mul ih (ha i) (apply_nonneg ..) (radiusWeight_nonneg ..))

lemma seminorm_monoEval_le_pow (h1 : v 1 ≤ 1) (hB : 0 ≤ B)
    {a : σ → R} (ha : ∀ i, v (a i) ≤ B) (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ B ^ m.degree := by
  exact (seminorm_monoEval_le (r := fun _ => ⟨B, hB⟩) h1 ha m).trans_eq
    (radiusWeight_const ⟨B, hB⟩ m)

end Seminorm

section Norm

variable [SeminormedCommRing R]

lemma norm_affine [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    ‖affine M b i‖ = (∑ j, ‖M i j‖) + ‖b i‖ := by
  simp [norm_eq_l1, l1_affine]

lemma norm_eq_sum_on [Fintype I] (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ‖p‖ = ∑ i, ‖coeff (idx i) p‖ := by
  rw [norm_eq_l1]
  simpa using l1_eq_sum_on (SeminormedRing.toRingSeminorm R) 1 idx hi hp

lemma norm_fromCoeffs [Finite σ] (c : Mon σ d → R) :
    ‖fromCoeffs c‖ = ∑ m, ‖c m‖ := by
  rw [norm_eq_sum_on Mon.val Mon.val_injective
    (totalDegree_le_iff_Mon.mp (totalDegree_fromCoeffs c))]
  simp_rw [← coeffVec_apply, coeffVec_fromCoeffs]

lemma sum_norm_affMat_eq [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ = ‖monoEval m.val (affine M b)‖ := by
  rw [← norm_fromCoeffs, fromCoeffs_affMat]

lemma norm_affine_le [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (i : τ) :
    ‖affine M b i‖ ≤ (Fintype.card σ + 1 : ℝ) * B := by
  rw [norm_affine, add_mul, one_mul]
  refine add_le_add ?_ (hb i)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM i j)

variable [NormOneClass R]

lemma norm_monoEval_le (hB : 0 ≤ B) {a : σ → R}
    (ha : ∀ i, ‖a i‖ ≤ B) (m : σ →₀ ℕ) :
    ‖monoEval m a‖ ≤ B ^ m.degree :=
  seminorm_monoEval_le_pow (v := SeminormedRing.toRingSeminorm R) (by simp) hB ha m

lemma norm_evalVec_le (hB : 1 ≤ B) {a : σ → R} (ha : ∀ i, ‖a i‖ ≤ B) (m : Mon σ d) :
    ‖evalVec d a m‖ ≤ B ^ d :=
  (norm_monoEval_le (zero_le_one.trans hB) ha m.val).trans (pow_le_pow_right₀ hB m.le)

variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}

lemma sum_norm_affMat_le_of_affine (hB : 1 ≤ B)
    (h : ∀ i, ‖affine M b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d := by
  rw [sum_norm_affMat_eq]
  exact norm_evalVec_le hB h m

lemma sum_norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  sum_norm_affMat_le_of_affine (one_le_mul_of_one_le_of_one_le (by simp) hB)
    (norm_affine_le hM hb) m

lemma norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le hB hM hb m)

end Norm

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Costs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.aux_form _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_aux _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_tag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Instruction costs

* `Small a b`: small samples and controls (log entry bound `a`), and
  moves (bound `b`). Leads to bounds on the entire matrices
  (`Small.ops`, `OpBound.full`). We keep a charge factor for
  archimedean overhead, so this also works for height calculations.
* `Approx r p`: instructionwise near equality, with rank and precision.
  See `approx_move` and `approx`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox PolyAction
open scoped Kronecker
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {δ a b c : ℝ} {I J S U V : Type}
  {m m' : e.Machine K}

section Blocks

lemma small_z : ‖(0 : K)‖ ≤ exp a := by simpa using Real.exp_nonneg a

lemma small_elim {x : I → K} {y : J → K} (hx : VecSmall a x) (hy : VecSmall a y) :
    VecSmall a (Sum.elim x y) := by
  rintro (i | j)
  · exact hx _
  · exact hy _

lemma small_blocks {A : Matrix I U K} {B : Matrix I V K}
    {C : Matrix J U K} {D : Matrix J V K}
    (ha : MatSmall a A) (hb : MatSmall a B) (hc : MatSmall a C) (hd : MatSmall a D) :
    MatSmall a (Matrix.fromBlocks A B C D) := by
  rintro (_|_) (_|_)
  · exact ha _ _
  · exact hb _ _
  · exact hc _ _
  · exact hd _ _

variable [DecidableEq S]

lemma small_routed (p : Equiv.Perm S) {A : S → Matrix V U K}
    (h : ∀ i, MatSmall a (A i)) : MatSmall a (routed p A) := by
  intro i j
  rw [routed, of_apply]
  split
  · exact h _ _ _
  · exact small_z

end Blocks

/-! ## Size -/

lemma fee_one : Fee K 1 := .inl rfl

lemma Fee.nonneg (h : Fee K δ) : 0 ≤ δ := by rcases h with rfl|⟨rfl,-⟩ <;> norm_num

lemma padding_ge (e : Layout) : e.ℓ ≤ e.padding := by
  unfold padding; linarith [e.one_le_s]

lemma padding_nonneg (e : Layout) : 0 ≤ e.padding :=
  le_trans (le_trans (by positivity) e.valid.ell_ge) e.padding_ge

lemma small_aff (hδ : Fee K δ) (ha : 0 ≤ a)
    {M : Matrix e.JointIdx e.JointIdx K} {x}
    (hM : MatSmall (a + e.padding * δ) M) (hx : VecSmall (a + e.padding * δ) x) :
    MatSmall (e.toll a δ) (affMat e.deg M x) := by
  intro i j
  rw [toll, Real.exp_nat_mul]
  have hB := Real.one_le_exp (add_nonneg ha (mul_nonneg e.padding_nonneg hδ.nonneg))
  rcases hδ with rfl | ⟨rfl,h⟩
  · apply le_trans (norm_affMat_le hB hM hx _ _)
    conv_rhs => rw [Real.exp_add, mul_comm (exp _)]
    gcongr
    rw [mul_one]
    exact Real.add_one_le_exp _
  · rw [mul_zero (Fintype.card e.JointIdx : ℝ), add_zero]
    exact seminorm_affMat_nonarch_le (v := SeminormedRing.toRingSeminorm K)
      IsUltrametricDist.isNonarchimedean_norm (by simp) hB hM hx i j

lemma small_aff_plain (ha : 0 ≤ a)
    {M : Matrix e.JointIdx e.JointIdx K} {x}
    (hM : MatSmall a M) (hx : VecSmall a x) :
    MatSmall (e.toll a 1) (affMat e.deg M x) :=
  have h : a ≤ a + e.padding * 1 := by simpa using e.padding_nonneg
  small_aff fee_one ha (hM.mono h) (hx.mono h)

lemma Gauge.Tame.small {g : e.Gauge K} (hg : g.Tame a) (ha : 0 ≤ a) :
    MatSmall (e.toll a 1) g.mat :=
  small_routed _ fun s => small_aff_plain ha
    (small_blocks (hg.linear s).mat .zero .zero (MatSmall.one.mono ha))
    (small_elim (hg.offset s) .zero)

/-! ## Perturbations -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Ideal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Mobile.family_label
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ideal execution

In this file we execute the entire mobile recipe on the nose with
ideal path transportation. Read speeds are dialed by an inverse to
the system of transported readers. We work sector-by-sector with
correct guesses, using play of evaluation vectors. The result is
in the format needed to give demonstrations in the compiler, up
to endpoint projections for degree purposes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)
open MatrixApprox
open Compiler (Plays)

section Play
variable {S U V W : Type} [Fintype U] [Fintype V]

namespace Sends

variable {A : Matrix (S × V) (S × U) ℂ} {s t : S} {x : U → ℂ} {y : V → ℂ}

lemma one [DecidableEq (S × U)] (s : S) (x : U → ℂ) : Sends 1 s x s x := by
  rw [Sends, transpose_one]
  exact Plays.one _ _

lemma then_mul [Fintype S] (h : Sends A s x t y)
    {B : Matrix (S × W) (S × V) ℂ} {u z} (h' : Sends B t y u z) :
    Sends (B * A) s x u z := by
  rw [Sends, transpose_mul]
  exact Plays.mul h h'

variable [DecidableEq S]

omit [Fintype V]

lemma iff_blk :
    Sends A s x t y ↔ ∀ i, blk A i s *ᵥ x = if i = t then y else 0 := by
  constructor
  · intro h i
    funext j
    have e := Plays.coeff h i j
    by_cases hi : t = i
    · subst t; simpa [mulVec, dotProduct, blk_apply, mul_comm] using e
    · simpa [mulVec, dotProduct, blk_apply, mul_comm, hi, Ne.symm hi] using e
  · intro h i j
    have e := congrFun (h i) j
    by_cases hi : t = i
    · subst t; simpa [mulVec, dotProduct, blk_apply, mul_comm] using e
    · simpa [mulVec, dotProduct, blk_apply, mul_comm, hi, Ne.symm hi] using e

lemma route (p : Equiv.Perm S) (B : S → Matrix V U ℂ) (h : B s *ᵥ x = y) :
    Sends (routed p B) s x (p s) y := by
  rw [iff_blk]
  intro i
  rw [blk_routed]
  split
  · exact h
  · simp

end Sends
end Play

variable {e : Layout}

lemma sends_gauge (g : e.Gauge ℂ) (s z μ) :
    Sends g.mat s (point z μ) (g.perm s) (point ((g.aff s).act z) μ) :=
  Sends.route g.perm (fun s => reg (g.aff s)) (reg_point ..)

namespace Paths
variable {w : e.WorldData} (f : Paths w)

lemma copied_ideal (v) (T : GL e.B ℤ) (p : Equiv.Perm e.J) :
    copied (w.ideal v T p) =
      routed (Equiv.prodCongr (Equiv.refl e.Slot) p)
        (fun _ => registerMat e (w.action v T).val) := by
  ext ⟨⟨s,i⟩,u⟩ ⟨⟨t,j⟩,x⟩
  by_cases h : s = t <;> simp [copied, World.ideal, routed, h]

variable (M : Matrix e.B e.B ℂ)

lemma sum_gain (b Z) : ∑ a, f.gain M b Z a = memoryGain M b *ᵥ Z := by
  have h := show (memoryGain M b * f.L) *ᵥ (reads w.r f.T *ᵥ Z) = memoryGain M b *ᵥ Z by
    rw [mulVec_mulVec, Matrix.mul_assoc, f.reads_ok, Matrix.mul_one]
  rw [← h]
  funext i
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  change ((e.n : ℂ) * (reads w.r f.T *ᵥ Z) a) * ((memoryGain M b * f.L) i a / e.n) =
    (memoryGain M b * f.L) i a * (reads w.r f.T *ᵥ Z) a
  have hn : (e.n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne e.n
  rw [mul_comm (e.n : ℂ), mul_assoc, mul_div_cancel₀ _ hn, mul_comm]

namespace Ideal
variable {f M} {m : e.Machine ℂ} (hi : f.Ideal M m)
include hi

lemma sends_out (a s z μ) :
    Sends (m.op (.step false a)) s (point z μ)
      (f.perm a s) (point (f.Tdr a • z) μ) := by
  rw [Machine.op, hi.move, Paths.move, copied_ideal]
  exact Sends.route _ _ (register_point ..)

lemma sends_return (a s z μ) :
    Sends (m.op (.step true a)) (f.perm a s) (point (f.Tdr a • z) μ)
      s (point z μ) := by
  have h : w.action true (f.T a)⁻¹ = (f.Tdr a)⁻¹ := by
    simp [Tdr, World.action, mul_assoc]
  rw [Machine.op, hi.move, Paths.move, copied_ideal, h]
  generalize he : (f.perm a) s = t
  rw [← (f.perm a).symm_apply_apply s, he]
  apply Sends.route
  rw [register_point, ← gsmul, inv_smul_smul]

variable {s : e.Sector} {b : Bool} {x : e.B → ℤ}

lemma sends_scan (hc : f.Correct m s b x) (a z μ) :
    Sends (m.op (.scan b a)) (f.perm a s) (point (f.Tdr a • z) μ)
      (f.perm a s)
      (point (f.Tdr a • z) (μ + f.gain M b (SumPoint (w.P false) e.n z x) a)) := by
  rw [Machine.op]
  apply Sends.route
  have hx : reduce e.n (f.T a • x) = m.position true (f.perm a s) := by
    rw [reduce_gsmul, hc.lift, Machine.position, Machine.position, hi.handle]
    change glCast e.Z (f.T a) • (w.handle false s.2 • s.1.u) =
      w.handle true (f.p a s.2) • s.1.u
    rw [f.transport, mul_smul]
  have hp (y : e.B → ℂ) : (w.P (!false) • y) m.r = y m.r := by
    rw [hi.r]; exact f.valid.reader y
  rw [Machine.scan_point, scan_read m b a hp hx, hi.r,
    show (f.perm a s).1 = s.1 from rfl, hc.guess, sub_self, add_zero, Tdr,
    sumPoint_action, hi.ctl]
  rfl

lemma sends_scanList (hc : f.Correct m s b x) (a z μ) :
    Sends (m.run (scanList b a)) s (point z μ)
      s (point z (μ + f.gain M b (SumPoint (w.P false) e.n z x) a)) := by
  simp only [scanList, Machine.run_cons, Machine.run_nil, mul_one]
  exact ((hi.sends_out a s z μ).then_mul (hi.sends_scan hc a z μ)).then_mul
    (hi.sends_return a s z _)

lemma sends_many (hc : f.Correct m s b x) (z μ) (l : List e.B) (hl : l.Nodup) :
    Sends (m.run (l.flatMap (scanList b))) s (point z μ)
      s (point z (μ + ∑ a ∈ l.toFinset, f.gain M b (SumPoint (w.P false) e.n z x) a)) := by
  induction l with
  | nil =>
    simp only [List.flatMap_nil, Machine.run_nil, List.toFinset_nil, Finset.sum_empty, add_zero]
    exact Sends.one _ _
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, Machine.run_append, List.toFinset_cons,
      Finset.sum_insert (by simpa), add_comm (f.gain M b _ a), ← add_assoc]
    exact (ih hl).then_mul (hi.sends_scanList hc a z _)

end Ideal

lemma sumPoint_place (x Z) :
    SumPoint (w.P false) e.n (place w x Z) x = Z := by simp [sumPoint_def, place]

namespace Ideal
variable {f M} {m : e.Machine ℂ} (hi : f.Ideal M m)
  {s : e.Sector} {x : e.B → ℤ}
include hi

lemma sweep {b} (hc : f.Correct m s b x) (Z μ) :
    Sends (m.run (e.sweepList b)) s (point (place w x Z) μ)
      s (point (place w x Z) (μ + memoryGain M b *ᵥ Z)) := by
  simpa only [sweepList, Finset.toList_toFinset, sumPoint_place, sum_gain] using
    hi.sends_many hc (place w x Z) μ Finset.univ.toList (Finset.nodup_toList _)

lemma write (s x Z p q) :
    Sends (m.op .write) s (point (place w x Z) (Sum.elim p q))
      s (point (place w x (Z+q)) (Sum.elim p q)) := by
  rw [Machine.op, hi.ctl]
  apply Sends.route
  rw [write_point, Sum.elim_comp_inr]
  unfold place
  rw [add_sub_right_comm, smul_add]
  rfl


omit hi in
lemma pulse_pair (w : e.WorldData) (m : e.Machine ℂ) (s : e.Sector) (x y Z) :
    let t := m.pulsePerm false s
    let W := SumPoint (w.P false) e.n (m.η s.1.tag) y
    let z := place w x Z
    let z' := place w (x+y) (Z+W)
    (∀ μ, Sends (m.op (.pulse false)) s (point z μ) t (point z' μ)) ∧
    (∀ μ, Sends (m.op (.pulse true)) t (point z' μ) s (point z μ)) := by
  intro t W z z'
  have hz : z' = z + m.η s.1.tag := by
    unfold z z' W place
    simp only [sumPoint_def, frac_add, smul_sub, smul_add, smul_inv_smul]
    abel
  constructor
  · intro μ
    rw [Machine.op]
    apply Sends.route
    rw [shift_point, signed_false, hz]
  · intro μ
    have hst : m.pulsePerm true t = s := m.pulsePerm_cancel _
    rw [Machine.op]
    conv => arg 4; rw [← hst]
    apply Sends.route
    rw [shift_point, signed_true, show t.1.tag = s.1.tag from rfl, hz, add_neg_cancel_right]

lemma execution {y}
    (hc : f.Correct m s false x)
    (hc' : f.Correct m (m.pulsePerm false s) true (x+y))
    (v p q) :
    let W := SumPoint (w.P false) e.n (m.η s.1.tag) y
    Sends m.full s (point (place w x (-v)) (Sum.elim p q))
      s (point (place w x q) (Sum.elim (p - M *ᵥ W) v)) := by
  intro W
  let Z := -v + q
  have hw := hi.write s x (-v) p q
  have h1 := hi.sweep hc Z (Sum.elim p q)
  have e1 : Sum.elim p q + memoryGain M false *ᵥ Z = Sum.elim (p + M *ᵥ Z) v := by
    rw [memoryGain, fromRows_mulVec, neg_mulVec, one_mulVec, ← Sum.elim_add_add,
      show q + -Z = v by unfold Z; abel]
  rw [e1] at h1
  obtain ⟨hp, hp'⟩ := pulse_pair w m s x y Z
  have h2 := hi.sweep hc' (Z+W) (Sum.elim (p + M *ᵥ Z) v)
  have e2 : Sum.elim (p + M *ᵥ Z) v + memoryGain M true *ᵥ (Z+W) =
      Sum.elim (p - M *ᵥ W) v := by
    rw [memoryGain, fromRows_mulVec, neg_mulVec, zero_mulVec, mulVec_add M Z W,
      ← Sum.elim_add_add, add_zero]
    exact congrArg (fun u => Sum.elim u v) (by abel)
  rw [e2] at h2
  have hw' := hi.write s x Z (p - M *ᵥ W) v
  rw [show Z + v = q by unfold Z; abel] at hw'
  simp only [Machine.full, recipe, Machine.run_append, Machine.run_cons,
    Machine.run_nil, mul_one, mul_assoc]
  exact ((((hw.then_mul h1).then_mul (hp _)).then_mul h2).then_mul (hp' _)).then_mul hw'

end Ideal
end Paths

namespace Paths

lemma act_output (w : e.WorldData) (s Z) :
    ((output w).aff s).act (place w (posLift w (idle s)) Z) = Z :=
  sumPoint_place (w := w) _ _

lemma act_encoder (w : e.WorldData) (s v) :
    ((encoder w).aff s).act v = place w (posLift w (idle s)) (-v) := by
  simp only [encoder, place, smul_sub, smul_neg, AGL.act, Units.val_neg, neg_mulVec]
  rfl

lemma output_tame {w : e.WorldData} (hw : w.Valid) : (output w).Tame (5 * e.s) := by
  have h := (hw.P_bound false).inv
  have hs := e.one_le_s
  constructor
  · exact fun _ => h.mono (by linarith)
  · exact fun _ => (vals_bound _).mono (by positivity)
  · intro s; rw [AGL.offset_inv]
    exact ((vals_bound _).gsmul h.inv).neg.mono (by linarith [e.log_cardB])

lemma encoder_tame {w : e.WorldData} (hw : w.Valid) : (encoder w).Tame (5 * e.s) := by
  have h := hw.P_bound false
  have hs := e.one_le_s
  have hn : GLBound e.s (-w.P false) := by
    constructor
    · exact h.mat.neg
    · rw [_root_.inv_neg]
      exact h.inv.mat.neg
  have hv (s : e.Sector) : VecSmall (2 * e.s) ((encoder w).aff s).offset :=
    ((vals_bound _).gsmul h).neg.mono (by linarith [e.log_cardB])
  constructor
  · exact fun _ => hn.mono (by linarith)
  · exact fun s => (hv s).mono (by linarith)
  · intro s; rw [AGL.offset_inv]
    exact ((hv s).gsmul hn.inv).neg.mono (by linarith [e.log_cardB])

variable {w : e.WorldData} {m : e.Machine ℂ} (f : Paths w)

variable {f} {M : Matrix e.B e.B ℂ}

lemma Ideal.sends (hi : f.Ideal M m) (l : Lifts m e.s) (i t v p q) :
    let s := f.pick l (i,t)
    Sends (twist (output w) (encoder w)⁻¹ m.full)
      s (point v (Sum.elim p q))
      s (point q (Sum.elim (p - M *ᵥ l.point (w.P false) t) v)) := by
  intro s
  let x := posLift w i
  have hx : reduce e.n x = m.position false s := by
    rw [Machine.position, hi.handle]
    exact reduce_vals _
  have hg := (f.guesses i (l.x t) (l.bounded t)).property
  have hc : f.Correct m s false x := ⟨hx, hg false⟩
  have hc' : f.Correct m (m.pulsePerm false s) true (x + l.x t) := by
    refine ⟨?_, hg true⟩
    rw [Machine.position_pulsePerm, reduce_add, hx, l.lifts]
    rfl
  have he := sends_gauge (encoder w) s v (Sum.elim p q)
  rw [act_encoder] at he
  have ho := sends_gauge (output w) s (place w (posLift w (idle s)) q)
    (Sum.elim (p - M *ᵥ l.point (w.P false) t) v)
  rw [act_output] at ho
  rw [twist, inv_inv, mul_assoc]
  exact (he.then_mul (hi.execution hc hc' v p q)).then_mul ho

end Paths

/-! ## Mixing and masking samples

We may use only a subset of samples as the output of an amplification step.
It is convenient to zero the columns outside that subset.
-/

lemma mul_mask (A : e.FullMat ℂ) (T : Finset e.SampleIdx) (i j) :
    (A * mask T) i j = if j.1.1.tag ∈ T then A i j else 0 := by
  simp [mask, mul_ite]

lemma blk_mask (T : Finset e.SampleIdx) (A : e.FullMat ℂ) (i j) :
    blk (A * mask T) i j = if j.1.tag ∈ T then blk A i j else 0 := by
  ext
  rw [blk_apply, mul_mask]
  split <;> rfl

lemma Paths.Ideal.sends_mask {w : e.WorldData} {f : Paths w} {M m}
    (hi : f.Ideal M m) (l : Lifts m e.s) {T : Finset e.SampleIdx} (i) {t} (ht : t ∈ T) (v p q) :
    let s := f.pick l (i,t)
    Sends (twist (Paths.output w) (Paths.encoder w)⁻¹ (m.full * mask T))
      s (point v (Sum.elim p q))
      s (point q (Sum.elim (p - M *ᵥ l.point (w.P false) t) v)) := by
  intro s
  rw [Sends.iff_blk]
  intro j
  have h := Sends.iff_blk.mp (hi.sends l i t v p q) j
  have hb (A) : blk (twist (Paths.output w) (Paths.encoder w)⁻¹ A) j s =
      reg ((Paths.output w).aff j) * blk A j s * reg ((Paths.encoder w)⁻¹.aff s)⁻¹ :=
    blk_twist (Paths.output w) (Paths.encoder w)⁻¹ A j s
  rw [hb, blk_mask, ite_eq_left (show s.1.tag ∈ T from ht), ← hb]
  exact h

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Polynomial
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomiality after localization

This file handles two uses of low degree.

* In flat gauges, produce the expansion used for terminal behavior.
* For amplification of good behavior, show polynomial dependence
  of an entire sample-sliced recipe on the sample grid coordinates
  after labels have been made zero (at a fine localization). Here
  degree relative to row degree matters, for resampling with a
  prescribed number of samples.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction
open Compiler (Kernel Expands)
open MvPolynomial (totalDegree eval C)

variable {e : Layout}

/-! ## Flat block expansion -/

/-! ## Zero-label family and slicing by sample -/

/-! ## Resampling the clean slices -/

open MatrixApprox

lemma front_kept (e : Layout) (i) : e.front i ∈ e.keep := by
  simp [keep]

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MumfordTate_L_TapeAlgebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrix identities for jets

`pack n` stacks the first `n` coefficients of a power series matrix vertically.
Multiplying power series = lower triangular convolution on coefficients.
For polynomials (`packPoly`), we also consider translation.

Also `probe`, stacking coefficients horizontally in reverse order:
`probe n A * pack n B` is a single coefficient of a product.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open scoped Kronecker Polynomial PowerSeries

variable {K I J S T : Type}

section Layout
variable {X Y P Q U : Type}

theorem layout_apply (A : Matrix (I × X × P) (J × Y × Q) K) (i j) :
    layout A i j = A (i.1.1, i.1.2, i.2) (j.1.1, j.1.2, j.2) := rfl

theorem layout_mul [AddCommMonoid K] [Mul K] [Fintype S] [Fintype T] [Fintype U]
    (A : Matrix (I × X × P) (S × T × U) K) (B : Matrix (S × T × U) (J × Y × Q) K) :
    layout (A * B) = layout A * layout B :=
  (Matrix.submatrix_mul_equiv ..).symm

end Layout

end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Rect
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.mat_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.run_nil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sum versus product monomial coordinates

Use row selections along the two embeddings to pass between joint and
rectangular degrees.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction.Rect

open Matrix
open scoped Kronecker

variable {I J K R : Type*}

section
variable [Semiring R]

lemma select_apply [DecidableEq J] (f : I → J) (i j) :
    select R f i j = if f i = j then (1 : R) else 0 := by
  unfold select
  simp [Matrix.one_apply]

lemma select_mulVec [Fintype J] (f : I → J) (x : J → R) :
    select R f *ᵥ x = x ∘ f := by
  classical
  ext
  simp [mulVec, dotProduct, select_apply]

lemma mul_select_apply [Fintype I] (A : Matrix K I R) (f : I ↪ J) (k i) :
    (A * select R f) k (f i) = A k i := by
  classical
  simp [Matrix.mul_apply, select_apply]

end

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {a b d : ℕ}

lemma fuse_val (h : a+b ≤ d) (mn : Mon σ a × Mon τ b) :
    (fuse h mn).val = mn.1.val.sumElim mn.2.val := rfl

section
variable [CommSemiring R]

lemma select_fuse_evalVec (h : a+b ≤ d) (x : σ → R) (y : τ → R) :
    select R (fuse h) *ᵥ evalVec d (Sum.elim x y) = ev a b x y := by
  rw [select_mulVec]
  ext
  simp [fuse_val, ev, evalVec_prod, Fintype.prod_sum_type]

lemma select_split_ev (x : σ → R) (y : τ → R) :
    select R split *ᵥ ev d d x y = evalVec d (Sum.elim x y) := by
  rw [select_mulVec]
  ext
  simp [Rect.split, ev, evalVec_prod, Fintype.prod_sum_type]

lemma affMat_one_mulVec_ev [DecidableEq τ]
    (M : Matrix σ σ R) (c : σ → R) (x : σ → R) (y : τ → R) :
    (affMat a M c ⊗ₖ (1 : Matrix (Mon τ b) _ R)) *ᵥ ev a b x y =
    ev a b (M *ᵥ x + c) y := by
  ext ⟨m,n⟩
  rw [ev, ← affMat_mulVec_evalVec]
  simp [mulVec, dotProduct, ev, Fintype.sum_prod_type, Matrix.one_apply,
    Finset.sum_mul, mul_assoc]

end

lemma ev_ext [Field K] [Infinite K] {A B : Matrix I (Mon σ a × Mon τ b) K}
    (h : ∀ x y, A *ᵥ ev a b x y = B *ᵥ ev a b x y) : A = B := by
  classical
  have : A * select K (fuse le_rfl) = B * select K (fuse le_rfl) := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext_on (span_evalVec (a+b))
    rintro _ ⟨x, rfl⟩
    rw [← Sum.elim_comp_inl_inr x]
    simp only [Matrix.toLin'_apply, ← mulVec_mulVec, select_fuse_evalVec]
    exact h _ _
  ext
  rw [← mul_select_apply A (fuse le_rfl), this, mul_select_apply]

end OAI.NumberTheory.Transcendence.PolyAction.Rect
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Endpoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint to rectangular endpoint degrees

This is the only change of gate format in the mobile obstruction.
We switch to separated degrees because the compiler strategy allows
independent port actions (and not general actions involving the memory).
Our gauge actions descend, in the appropriate direction, to the separated
degrees.

We use the convenience predicate `Down` on *joint* matrices. It senses
the Strategy applied to the formatted gate (passing to rectangular
degrees, transposing, and placing the memory).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction Rect
open Real (exp)
open MumfordTate.L (layout)
open Compiler MatrixApprox Tensor.Sensor

variable (e : Layout)

variable (R : Type) [CommRing R]

variable {e R}

variable {K : Type} {r a : ℝ}

lemma head_ev (z : e.B → R) (x : e.Memory → R) :
    e.head R *ᵥ ev e.deg e.deg z x = point z x :=
  select_split_ev z x

lemma tail_point (z : e.B → R) (x : e.Memory → R) :
    e.tail R *ᵥ point z x = ev e.edge e.edge z x :=
  select_fuse_evalVec e.edge2_le z x

lemma reads_rectified {A : e.FullMat ℂ} {s w}
    (h : ∀ v x t, Sends A s (point v (Sum.elim x t)) s (point t (Sum.elim (x - w) v))) :
    Reads (rectified A)ᵀ Mon.val Mon.val Mon.val Mon.val s w := by
  intro v x t
  have h₀ : Sends (e.entry ℂ) s (ev _ _ v (Sum.elim x t)) s (point v (Sum.elim x t)) := by
    rw [entry, kron_as_routed]
    exact Sends.route _ _ (head_ev _ _)
  have h₁ : Sends (e.exit ℂ) s (point t (Sum.elim (x - w) v)) s
      (ev _ _ t (Sum.elim (x - w) v)) := by
    rw [exit, kron_as_routed]
    exact Sends.route _ _ (tail_point _ _)
  exact h₀.then_mul ((h v x t).then_mul h₁)

/-! ## Endpoint transformations -/

lemma regPort_ev (d) (f : AGL e.B R) (z x) :
    regPort d f *ᵥ ev d d z x = ev d d (f.act z) x :=
  affMat_one_mulVec_ev _ _ _ _

lemma vertical_regPort (g : e.Gauge R) (d) :
    Vertical (routed g.perm fun s => regPort d (g.aff s)) := by
  refine ⟨routed g.perm (fun s => (AGL.sym d (g.aff s)).val), ?_⟩
  ext
  simp [MumfordTate.L.layout_apply, routed, regPort, ite_mul]

lemma slides_gauge [Field K] [Infinite K] (g : e.Gauge K) : Slides g.mat := by
  constructor <;> refine ⟨_, vertical_regPort g _, ?_⟩ <;> rw [g.mat_def]
  · rw [entry, kron_as_routed, routed_mul_routed, routed_mul_routed, mul_one, one_mul]
    congr 1
    funext s
    apply ev_ext; intro z x
    simp only [← mulVec_mulVec, head_ev, regPort_ev, reg_point]
    rfl
  · rw [exit, kron_as_routed, routed_mul_routed, routed_mul_routed, one_mul, mul_one]
    congr 1
    funext s
    apply point_ext; intro z x
    simp only [← mulVec_mulVec, reg_point, tail_point, regPort_ev]
    rfl

/-! ## Defeat predicate -/

section

variable [Field K] [CharZero K] {G : Strategy e.setup} {t : ℝ} {A : e.FullMat K}

lemma Down.sides (h : Down G t r A) {L R : e.FullMat K} (hl : Slides L) (hr : Slides R) :
    Down G t r (L * A * R) := by
  obtain ⟨l, ⟨x,hx⟩,hel⟩ := hl.2
  obtain ⟨q, ⟨y,hy⟩,heq⟩ := hr.1
  have : rectified (L*A*R) = l * rectified A * q := by
    unfold rectified
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hel]
    simp only [Matrix.mul_assoc, heq]
  rw [Down, formatted, this]
  change G.toGame.lost t r (layout _)ᵀ
  rw [MumfordTate.L.layout_mul, MumfordTate.L.layout_mul, hx, hy, transpose_mul, transpose_mul,
    ← Matrix.mul_assoc]
  exact Game.lost.transform h yᵀ (1 : Matrix _ _ K)ᵀ xᵀ (1 : Matrix _ _ K)ᵀ

end

variable [NormedField K] [CharZero K] {G : Strategy e.setup} {t p : ℝ} {A B : e.FullMat K}

lemma CloseDown.sides (h : CloseDown G t r p A) {L R : e.FullMat K} {p'}
    (hl : Slides L) (hr : Slides R)
    (ml : MatSmall a L) (mr : MatSmall a R) (hp : p' + 2*a + 2*e.bits ≤ p) :
    CloseDown G t r p' (L * A * R) := by
  obtain ⟨_,hc,ha⟩ := h
  refine ⟨_, hc.sides hl hr, ?_⟩
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact ((ml.mul ha).mul mr).mono (by unfold bits volume at hp; linarith)

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Trail
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trails

If a machine has bounded instructions and we want to come close to a
down gate, we can perturb the instructions through several machines,
possibly changing gauges a few times, and end with a machine that
has an *exactly* down gate. `Trail` is the operational form of the
conclusion: there's a set of nearby instructions ending with a
down gate.

Other operations (mixers in the resampling procedure) are done at
the whole gate level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox Compiler
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {m m' : e.Machine K} {a r p R t r' p' : ℝ} {G : Strategy e.setup}

variable [CharZero K]

/-! ## Whole gate operations -/

lemma CloseDown.wear {A : e.FullMat K} (h : CloseDown G t r p A) {g g'}
    (hg : Gauge.Tame g a) (hg' : Gauge.Tame g' a) (ha : 0 ≤ a)
    (hp : p' + e.dye a ≤ p) : CloseDown G t r p' (twist g g' A) :=
  h.sides (slides_gauge _) (slides_gauge _) (hg.small ha) (hg'.inv.small ha)
    (by rw [add_assoc]; exact hp)

/-! ## Paths and locality helpers -/

variable {w : e.WorldData} {u : w.Param → ℂ}

namespace Tray

variable (v : e.Tray)

lemma ideal_ideal (f : Paths w) (M) :
    f.Ideal M (v.ideal f M) :=
  ⟨rfl,rfl,rfl,rfl⟩

lemma Realizes.sends {v : e.Tray} {f : Paths w} {M X}
    (h : v.Realizes (w.P false) M X e.s) {T} (ht : e.keep ⊆ T) :
    ∃ pick : (e.Idle × e.SubSamples) ↪ e.Sector, ∀ i j,
      Reads (rectified (twist (Paths.output w) (Paths.encoder w)⁻¹
        ((v.ideal f M).full * mask T)))ᵀ
        PolyAction.Mon.val PolyAction.Mon.val PolyAction.Mon.val PolyAction.Mon.val
        (pick (i,j)) (X (e.front j)) := by
  obtain ⟨x,hx,hb,he⟩ := h
  let l : Lifts (v.ideal f M) e.s := ⟨x,hx,hb⟩
  refine ⟨((Function.Embedding.refl _).prodMap e.front).trans (f.pick l), fun i j => ?_⟩
  rw [← he]
  exact reads_rectified ((v.ideal_ideal f M).sends_mask l i (ht (e.front_kept j)))

end Tray
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable (e : Layout) [Big e]

private theorem ec99905_7019_1_0 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale e ec_h0

private theorem ec99905_7019_1_12 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_7019_1_0 e ec_h0).2

private theorem ec99905_7019_1_13 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_7019_1_0 e ec_h0).1

private theorem ec99905_7019_1_14 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_7019_1_12 e ec_h0).1

private theorem ec99905_7019_1_19 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_7019_1_42 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) n)) (@LT.lt Real Real.instLT (ec99905_7019_1_31 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) n)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_7019_1_31 e)

private theorem ec99905_7019_1_46 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_30 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_30 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_30 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_30 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_30 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_30 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_30 e) → @LE.le Real Real.instLE (ec99905_7019_1_30 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_30 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_7019_1_30 e)

private theorem ec99905_7019_1_52 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_31 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_31 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_31 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_31 e) → @LE.le Real Real.instLE (ec99905_7019_1_31 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_7019_1_31 e)

private theorem ec99905_7019_1_65 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_7019_1_44 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_7019_1_44 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec99905_7019_1_44

private theorem ec99905_7019_1_104 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_7019_1_3 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_7019_1_32 (ec99905_7019_1_3 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec99905_7019_1_12 e ec_h0).2

private theorem ec99905_7019_1_105 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_31 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) ec99905_7019_1_26)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) ec99905_7019_1_26)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_7019_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_31 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_31 e) → @LE.le Real Real.instLE (ec99905_7019_1_31 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) ec99905_7019_1_26) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_7019_1_52 e ec99905_7019_1_26 ((by decide +kernel))).2

private theorem ec99905_7019_1_106 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_30 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_30 e) ec99905_7019_1_18)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_30 e) ec99905_7019_1_18)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_7019_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_30 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_30 e) → @LE.le Real Real.instLE (ec99905_7019_1_30 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_30 e) ec99905_7019_1_18) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_7019_1_46 e ec99905_7019_1_18 ((by decide +kernel))).2

private theorem ec99905_7019_1_107 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_31 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) ec99905_7019_1_15)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) ec99905_7019_1_15)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_7019_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_31 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_31 e) → @LE.le Real Real.instLE (ec99905_7019_1_31 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) ec99905_7019_1_15) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_7019_1_52 e ec99905_7019_1_15 ((by decide +kernel))).2

private theorem ec99905_7019_1_112 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_30 e) ec99905_7019_1_18)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_7019_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_30 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_7019_1_106 e).2.1

private theorem ec99905_7019_1_120 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_7019_1_119)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_7019_1_119)) ec99905_7019_1_119) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_7019_1_119

private theorem ec99905_7019_1_122 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_7019_1_119) :=
  ec99905_7019_1_120.1

private theorem ec99905_7019_1_123 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_7019_1_3 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_7019_1_3 e) (ec99905_7019_1_104 e ec_h0)

private theorem ec99905_7019_1_136 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_7019_1_129 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_7019_1_129 e))) (ec99905_7019_1_129 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_7019_1_129 e)

private theorem ec99905_7019_1_139 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_7019_1_129 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_7019_1_136 e).1

private theorem ec99905_7019_1_151 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_127 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_127 e) → @LT.lt Real Real.instLT (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_7019_1_127 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_7019_1_127 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_127 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_127 e) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_127 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_127 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_127 e) → @LE.le Real Real.instLE (ec99905_7019_1_127 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_127 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_3 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_127 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_3 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)

private theorem ec99905_7019_1_153 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_133 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_133 e) → @LT.lt Real Real.instLT (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_7019_1_133 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_7019_1_133 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_133 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_133 e) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_133 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_133 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_133 e) → @LE.le Real Real.instLE (ec99905_7019_1_133 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_133 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_3 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_133 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_3 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)

private theorem ec99905_7019_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_127 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_127 e) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_127 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_127 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_127 e) → @LE.le Real Real.instLE (ec99905_7019_1_127 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_127 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_3 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_127 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_3 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_7019_1_151 e).2.2.2.2

private theorem ec99905_7019_1_156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_133 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_133 e) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_133 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_133 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_133 e) → @LE.le Real Real.instLE (ec99905_7019_1_133 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_133 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_3 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_133 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_3 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_7019_1_153 e).2.2.2.2

private theorem ec99905_7019_1_194 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177 ec99905_7019_1_16 ec99905_7019_1_177 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177

private theorem ec99905_7019_1_195 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177

private theorem ec99905_7019_1_196 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177

private theorem ec99905_7019_1_197 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_7019_1_193 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_7019_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99905_7019_1_193

private theorem ec99905_7019_1_198 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_7019_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_7019_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_7019_1_193

private theorem ec99905_7019_1_223 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_216 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_216 e) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_7019_1_216 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_7019_1_216 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_216 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_216 e) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_216 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_216 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_216 e) → @LE.le Real Real.instLE (ec99905_7019_1_216 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_216 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_216 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_7019_1_216 e)

private theorem ec99905_7019_1_224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_7019_1_31 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_7019_1_137 e) (ec99905_7019_1_31 e) (ec99905_7019_1_139 e) (ec99905_7019_1_14 e ec_h0)

private theorem ec99905_7019_1_238 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e) ec99905_7019_1_40 (ec99905_7019_1_215 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e)

private theorem ec99905_7019_1_239 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_40 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e)

private theorem ec99905_7019_1_240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e)

private theorem ec99905_7019_1_241 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_40 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e)

private theorem ec99905_7019_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_236 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_236 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_7019_1_236 e)

private theorem ec99905_7019_1_243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_7019_1_163 e) (ec99905_7019_1_163 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_163 e) (ec99905_7019_1_163 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_7019_1_163 e) (ec99905_7019_1_163 e)

private theorem ec99905_7019_1_256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_216 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_163 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_216 e) → @LT.lt Real Real.instLT (ec99905_7019_1_163 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_7019_1_216 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_163 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_7019_1_216 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_7019_1_163 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_216 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_163 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_216 e) → @LE.le Real Real.instLE (ec99905_7019_1_163 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_216 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_163 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_216 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_7019_1_163 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_216 e) → @LE.le Real Real.instLE (ec99905_7019_1_216 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_163 e) → @LE.le Real Real.instLE (ec99905_7019_1_163 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_216 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_163 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_216 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_163 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_223 e (ec99905_7019_1_163 e)

private theorem ec99905_7019_1_262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_70 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e)

private theorem ec99905_7019_1_264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e)

private theorem ec99905_7019_1_265 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_70 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e)

private theorem ec99905_7019_1_266 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e) ec99905_7019_1_70 (ec99905_7019_1_253 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e)

private theorem ec99905_7019_1_267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_263 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_263 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_263 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_7019_1_263 e)

private theorem ec99905_7019_1_268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_263 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_263 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_263 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_7019_1_263 e)

private theorem ec99905_7019_1_269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_263 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_263 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_7019_1_263 e)

private theorem ec99905_7019_1_270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_7019_1_261 e) (ec99905_7019_1_261 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_7019_1_261 e)

private theorem ec99905_7019_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_263 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_263 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_7019_1_263 e)

private theorem ec99905_7019_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_263 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_263 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_7019_1_263 e)

private theorem ec99905_7019_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_263 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_263 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_263 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_7019_1_263 e)

private theorem ec99905_7019_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_7019_1_151 e).1 ((ec99905_7019_1_107 e).1 (ec99905_7019_1_224 e ec_h0)) (ec99905_7019_1_104 e ec_h0)

private theorem ec99905_7019_1_289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_7019_1_153 e).1 ((ec99905_7019_1_105 e).1 (ec99905_7019_1_224 e ec_h0)) (ec99905_7019_1_104 e ec_h0)

private theorem ec99905_7019_1_290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_20 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e)

private theorem ec99905_7019_1_291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_20 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e)

private theorem ec99905_7019_1_293 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177 ec99905_7019_1_4 ec99905_7019_1_77 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177 ec99905_7019_1_4 ec99905_7019_1_124 ec99905_7019_1_77 ec99905_7019_1_194

private theorem ec99905_7019_1_294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e) ec99905_7019_1_20 (ec99905_7019_1_283 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e)

private theorem ec99905_7019_1_303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_292 e) ec99905_7019_1_81 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_292 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_292 e) (Nat.add ec99905_7019_1_81 l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_7019_1_292 e) ec99905_7019_1_81

private theorem ec99905_7019_1_314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e) ec99905_7019_1_25 (ec99905_7019_1_187 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_240 e ec99905_7019_1_25 (ec99905_7019_1_50 e) (ec99905_7019_1_187 e) (ec99905_7019_1_238 e)

private theorem ec99905_7019_1_324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e) ec99905_7019_1_41 ec99905_7019_1_209 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_264 e ec99905_7019_1_41 (ec99905_7019_1_145 e) ec99905_7019_1_209 (ec99905_7019_1_266 e)

private theorem ec99905_7019_1_326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e) ec99905_7019_1_6 ec99905_7019_1_82 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_240 e ec99905_7019_1_6 (ec99905_7019_1_145 e) ec99905_7019_1_82 (ec99905_7019_1_314 e)

private theorem ec99905_7019_1_328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_38 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e)

private theorem ec99905_7019_1_329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e) ec99905_7019_1_38 (ec99905_7019_1_325 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e)

private theorem ec99905_7019_1_330 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e)

private theorem ec99905_7019_1_331 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_38 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e)

private theorem ec99905_7019_1_336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e) ec99905_7019_1_1 (ec99905_7019_1_247 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e) ec99905_7019_1_1 (ec99905_7019_1_163 e) (ec99905_7019_1_247 e) (ec99905_7019_1_294 e)

private theorem ec99905_7019_1_337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_7019_1_163 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_20 ec99905_7019_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_291 e ec99905_7019_1_1 (ec99905_7019_1_163 e) (ec99905_7019_1_247 e) (ec99905_7019_1_294 e)

private theorem ec99905_7019_1_340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e) ec99905_7019_1_17 ec99905_7019_1_138 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_264 e ec99905_7019_1_17 ec99905_7019_1_124 ec99905_7019_1_138 (ec99905_7019_1_324 e)

private theorem ec99905_7019_1_345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e) ec99905_7019_1_11 ec99905_7019_1_78 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_264 e ec99905_7019_1_11 ec99905_7019_1_47 ec99905_7019_1_78 (ec99905_7019_1_340 e)

private theorem ec99905_7019_1_349 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e)) ec99905_7019_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_70 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_265 e (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_7019_1_345 e)

private theorem ec99905_7019_1_351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_292 e) (Nat.add (nat_lit 0) ec99905_7019_1_60) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_7019_1_292 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_7019_1_163 e) (nat_lit 0) ec99905_7019_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_7019_1_292 e)) (ec99905_7019_1_290 e ec99905_7019_1_1 (ec99905_7019_1_163 e) (ec99905_7019_1_247 e) (ec99905_7019_1_294 e)) ((ec99905_7019_1_156 e).1 (ec99905_7019_1_42 e ec99905_7019_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 5))).1 (ec99905_7019_1_123 e ec_h0))

private theorem ec99905_7019_1_353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)

private theorem ec99905_7019_1_355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)

private theorem ec99905_7019_1_356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)

private theorem ec99905_7019_1_357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_164 (ec99905_7019_1_352 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)

private theorem ec99905_7019_1_358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_7019_1_354 e)

private theorem ec99905_7019_1_359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_7019_1_354 e)

private theorem ec99905_7019_1_360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_7019_1_354 e)

private theorem ec99905_7019_1_361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_7019_1_354 e)

private theorem ec99905_7019_1_362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_7019_1_354 e)

private theorem ec99905_7019_1_363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_7019_1_354 e)

private theorem ec99905_7019_1_364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_7019_1_354 e)

private theorem ec99905_7019_1_365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_7019_1_354 e)

private theorem ec99905_7019_1_366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_7019_1_354 e)

private theorem ec99905_7019_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) ec99905_7019_1_32 ec99905_7019_1_169 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_7019_1_32) (Nat.mul n ec99905_7019_1_169) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_362 e ec99905_7019_1_32 ec99905_7019_1_169

private theorem ec99905_7019_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e) ec99905_7019_1_22 (ec99905_7019_1_308 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_330 e ec99905_7019_1_22 (ec99905_7019_1_304 e) (ec99905_7019_1_308 e) (ec99905_7019_1_329 e)

private theorem ec99905_7019_1_371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e) ec99905_7019_1_5 (ec99905_7019_1_275 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_330 e ec99905_7019_1_5 (ec99905_7019_1_162 e) (ec99905_7019_1_275 e) (ec99905_7019_1_369 e)

private theorem ec99905_7019_1_372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e)) (ec99905_7019_1_261 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_38 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_328 e (nat_lit 1) (ec99905_7019_1_261 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_7019_1_371 e)

private theorem ec99905_7019_1_373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_157 (ec99905_7019_1_350 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_157 (ec99905_7019_1_140 e) (ec99905_7019_1_350 e) (ec99905_7019_1_357 e)

private theorem ec99905_7019_1_374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_154 (ec99905_7019_1_348 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_154 (ec99905_7019_1_188 e) (ec99905_7019_1_348 e) (ec99905_7019_1_373 e)

private theorem ec99905_7019_1_375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (ec99905_7019_1_51 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 ec99905_7019_1_150) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e ec99905_7019_1_150 (ec99905_7019_1_51 e) (ec99905_7019_1_347 e) (ec99905_7019_1_374 e)

private theorem ec99905_7019_1_376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_150 (ec99905_7019_1_347 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_150 (ec99905_7019_1_51 e) (ec99905_7019_1_347 e) (ec99905_7019_1_374 e)

private theorem ec99905_7019_1_377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_146 (ec99905_7019_1_346 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_146 (ec99905_7019_1_50 e) (ec99905_7019_1_346 e) (ec99905_7019_1_376 e)

private theorem ec99905_7019_1_378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_131 (ec99905_7019_1_341 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_131 (ec99905_7019_1_145 e) (ec99905_7019_1_341 e) (ec99905_7019_1_377 e)

private theorem ec99905_7019_1_379 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_125 (ec99905_7019_1_339 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_125 (ec99905_7019_1_220 e) (ec99905_7019_1_339 e) (ec99905_7019_1_378 e)

private theorem ec99905_7019_1_380 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_298 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_301 ec99905_7019_1_298) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_363 e ec99905_7019_1_301 ec99905_7019_1_298 Bool.false Bool.false (ec99905_7019_1_361 e ec99905_7019_1_300 Bool.false (nat_lit 661913599) (ec99905_7019_1_365 e (ec99905_7019_1_188 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_7019_1_140 e)) ec99905_7019_1_231 ec99905_7019_1_244 (ec99905_7019_1_353 e ec99905_7019_1_154 (ec99905_7019_1_188 e) (ec99905_7019_1_348 e) (ec99905_7019_1_373 e)) (ec99905_7019_1_362 e (ec99905_7019_1_140 e) ec99905_7019_1_234 (nat_lit 10) (ec99905_7019_1_355 e ec99905_7019_1_157 (ec99905_7019_1_140 e) (ec99905_7019_1_350 e) (ec99905_7019_1_357 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_7019_1_128 e) ec99905_7019_1_26 ((by decide +kernel))).2.2.1))

private theorem ec99905_7019_1_381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (ec99905_7019_1_170 e) ec99905_7019_1_173 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_220 e) (ec99905_7019_1_170 e)) (Nat.add ec99905_7019_1_213 ec99905_7019_1_173) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_366 e (ec99905_7019_1_220 e) (ec99905_7019_1_170 e) ec99905_7019_1_213 ec99905_7019_1_173 (ec99905_7019_1_355 e ec99905_7019_1_125 (ec99905_7019_1_220 e) (ec99905_7019_1_339 e) (ec99905_7019_1_378 e))

private theorem ec99905_7019_1_382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 101) (ec99905_7019_1_188 e)) ec99905_7019_1_237 → @Eq Real (ec99905_7019_1_220 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 101) (ec99905_7019_1_188 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_214 ec99905_7019_1_237) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_365 e (ec99905_7019_1_220 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 101) (ec99905_7019_1_188 e)) ec99905_7019_1_214 ec99905_7019_1_237 (ec99905_7019_1_353 e ec99905_7019_1_125 (ec99905_7019_1_220 e) (ec99905_7019_1_339 e) (ec99905_7019_1_378 e))

private theorem ec99905_7019_1_383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_7019_1_21 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 ec99905_7019_1_117) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_353 e ec99905_7019_1_117 (ec99905_7019_1_21 e) (ec99905_7019_1_338 e) (ec99905_7019_1_379 e)

private theorem ec99905_7019_1_384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_117 (ec99905_7019_1_338 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_117 (ec99905_7019_1_21 e) (ec99905_7019_1_338 e) (ec99905_7019_1_379 e)

private theorem ec99905_7019_1_385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (ec99905_7019_1_21 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 ec99905_7019_1_117) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e ec99905_7019_1_117 (ec99905_7019_1_21 e) (ec99905_7019_1_338 e) (ec99905_7019_1_379 e)

private theorem ec99905_7019_1_386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_7019_1_140 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_7019_1_50 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_235 ec99905_7019_1_227) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_365 e (ec99905_7019_1_140 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_7019_1_50 e)) ec99905_7019_1_235 ec99905_7019_1_227 (ec99905_7019_1_353 e ec99905_7019_1_157 (ec99905_7019_1_140 e) (ec99905_7019_1_350 e) (ec99905_7019_1_357 e)) (ec99905_7019_1_362 e (ec99905_7019_1_50 e) ec99905_7019_1_221 (nat_lit 3) (ec99905_7019_1_355 e ec99905_7019_1_146 (ec99905_7019_1_50 e) (ec99905_7019_1_346 e) (ec99905_7019_1_376 e)))

private theorem ec99905_7019_1_387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_235 ec99905_7019_1_227) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_386 e (ec99905_7019_1_46 e ec99905_7019_1_27 ((by decide +kernel))).2.2.1

private theorem ec99905_7019_1_388 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_7019_1_160 (ec99905_7019_1_145 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e) (Nat.add ec99905_7019_1_211 ec99905_7019_1_208) ec99905_7019_1_160 (ec99905_7019_1_145 e) (Nat.add ec99905_7019_1_92 ec99905_7019_1_108) (ec99905_7019_1_72 ec99905_7019_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_7019_1_263 e) ec99905_7019_1_47 ec99905_7019_1_135 ec99905_7019_1_92 ec99905_7019_1_108 (ec99905_7019_1_265 e ec99905_7019_1_11 ec99905_7019_1_47 ec99905_7019_1_78 (ec99905_7019_1_340 e)) (ec99905_7019_1_272 e ec99905_7019_1_124 ec99905_7019_1_101 (nat_lit 64) (ec99905_7019_1_265 e ec99905_7019_1_17 ec99905_7019_1_124 ec99905_7019_1_138 (ec99905_7019_1_324 e)))) (ec99905_7019_1_262 e ec99905_7019_1_41 (ec99905_7019_1_145 e) ec99905_7019_1_209 (ec99905_7019_1_266 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_7019_1_268 e ec99905_7019_1_211 ec99905_7019_1_208 Bool.true Bool.true (ec99905_7019_1_268 e ec99905_7019_1_114 ec99905_7019_1_168 Bool.false Bool.true (ec99905_7019_1_271 e ec99905_7019_1_98 Bool.false (nat_lit 9) (ec99905_7019_1_273 e ec99905_7019_1_47 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_7019_1_94 (nat_lit 0) (ec99905_7019_1_262 e ec99905_7019_1_11 ec99905_7019_1_47 ec99905_7019_1_78 (ec99905_7019_1_340 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_7019_1_263 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec99905_7019_1_47 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec99905_7019_1_271 e ec99905_7019_1_158 Bool.true (nat_lit 63) (ec99905_7019_1_267 e ec99905_7019_1_134 ec99905_7019_1_49 ec99905_7019_1_111 ec99905_7019_1_95 (ec99905_7019_1_269 e ec99905_7019_1_124 ec99905_7019_1_102 (nat_lit 10) (ec99905_7019_1_262 e ec99905_7019_1_17 ec99905_7019_1_124 ec99905_7019_1_138 (ec99905_7019_1_324 e))) (ec99905_7019_1_272 e ec99905_7019_1_32 ec99905_7019_1_75 (nat_lit 7) (ec99905_7019_1_349 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177 (Nat.add ec99905_7019_1_85 ec99905_7019_1_62) ec99905_7019_1_134 ec99905_7019_1_49 (Nat.mul (nat_lit 10) ec99905_7019_1_69) (Nat.mul (nat_lit 7) ec99905_7019_1_35) (ec99905_7019_1_197 ec99905_7019_1_124 ec99905_7019_1_69 (nat_lit 10) (ec99905_7019_1_196 ec99905_7019_1_4 ec99905_7019_1_124 ec99905_7019_1_77 ec99905_7019_1_194)) (ec99905_7019_1_198 ec99905_7019_1_32 ec99905_7019_1_35 (nat_lit 7) (ec99905_7019_1_195 (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_7019_1_293)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_7019_1_193 ec99905_7019_1_132 ec99905_7019_1_45 ec99905_7019_1_85 ec99905_7019_1_62 (ec99905_7019_1_198 ec99905_7019_1_124 ec99905_7019_1_67 (nat_lit 100) (ec99905_7019_1_195 ec99905_7019_1_4 ec99905_7019_1_124 ec99905_7019_1_77 ec99905_7019_1_194)) (ec99905_7019_1_197 ec99905_7019_1_32 ec99905_7019_1_43 (nat_lit 70) (ec99905_7019_1_196 (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_7019_1_293)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec99905_7019_1_268 e ec99905_7019_1_165 ec99905_7019_1_103 Bool.false Bool.true (ec99905_7019_1_271 e ec99905_7019_1_159 Bool.false (nat_lit 9) (ec99905_7019_1_273 e ec99905_7019_1_54 (ec99905_7019_1_145 e) ec99905_7019_1_97 ec99905_7019_1_110 (ec99905_7019_1_269 e ec99905_7019_1_32 ec99905_7019_1_76 (nat_lit 100000) (ec99905_7019_1_262 e (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_7019_1_345 e))) (ec99905_7019_1_265 e ec99905_7019_1_41 (ec99905_7019_1_145 e) ec99905_7019_1_209 (ec99905_7019_1_266 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e) (Nat.add ec99905_7019_1_152 ec99905_7019_1_149) ec99905_7019_1_54 (ec99905_7019_1_145 e) (Nat.mul (nat_lit 100000) ec99905_7019_1_63) (ec99905_7019_1_48 ec99905_7019_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_7019_1_236 e) ec99905_7019_1_32 ec99905_7019_1_63 (nat_lit 100000) (ec99905_7019_1_241 e (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_7019_1_326 e))) (ec99905_7019_1_239 e ec99905_7019_1_6 (ec99905_7019_1_145 e) ec99905_7019_1_82 (ec99905_7019_1_314 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_7019_1_236 e) ec99905_7019_1_152 ec99905_7019_1_149 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_7019_1_236 e) ec99905_7019_1_141 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_7019_1_236 e) ec99905_7019_1_44 (ec99905_7019_1_50 e) ec99905_7019_1_84 ec99905_7019_1_90 (ec99905_7019_1_242 e ec99905_7019_1_32 ec99905_7019_1_64 (nat_lit 100) (ec99905_7019_1_239 e (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_7019_1_326 e))) (ec99905_7019_1_241 e ec99905_7019_1_25 (ec99905_7019_1_50 e) (ec99905_7019_1_187 e) (ec99905_7019_1_238 e)) (ec99905_7019_1_65 ec99905_7019_1_126 (ec99905_7019_1_50 e) (ec99905_7019_1_65 ec99905_7019_1_119 ec99905_7019_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_7019_1_119 ec99905_7019_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_7019_1_119 ec99905_7019_1_32 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_7019_1_126 ec99905_7019_1_119 ec99905_7019_1_120.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_7019_1_121 (ec99905_7019_1_30 e) (ec99905_7019_1_13 e ec_h0) ec99905_7019_1_122)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_7019_1_236 e) (ec99905_7019_1_71 e) (ec99905_7019_1_145 e) ec99905_7019_1_100 ec99905_7019_1_79 (ec99905_7019_1_242 e (ec99905_7019_1_50 e) ec99905_7019_1_91 (nat_lit 1000) (ec99905_7019_1_239 e ec99905_7019_1_25 (ec99905_7019_1_50 e) (ec99905_7019_1_187 e) (ec99905_7019_1_238 e))) (ec99905_7019_1_241 e ec99905_7019_1_6 (ec99905_7019_1_145 e) ec99905_7019_1_82 (ec99905_7019_1_314 e)) (ec99905_7019_1_112 e)))))) (ec99905_7019_1_271 e ec99905_7019_1_88 Bool.true (nat_lit 999551) (ec99905_7019_1_267 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_7019_1_32 (nat_lit 0) ec99905_7019_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_7019_1_263 e)) (ec99905_7019_1_349 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec99905_7019_1_389 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_7019_1_129 e) ec99905_7019_1_58 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_7019_1_129 e) ec99905_7019_1_58) (ec99905_7019_1_145 e) ec99905_7019_1_160 (ec99905_7019_1_19 (nat_lit 64) (ec99905_7019_1_129 e) ec99905_7019_1_32 ((ec99905_7019_1_106 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_7019_1_121 (ec99905_7019_1_30 e) ec99905_7019_1_122 (ec99905_7019_1_13 e ec_h0)))) (ec99905_7019_1_388 e ec_h0)

private theorem ec99905_7019_1_390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_7019_1_58 (ec99905_7019_1_129 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_7019_1_129 e) ec99905_7019_1_58 (ec99905_7019_1_389 e ec_h0)

private theorem ec99905_7019_1_391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_109 (ec99905_7019_1_335 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_109 (ec99905_7019_1_144 e) (ec99905_7019_1_335 e) (ec99905_7019_1_384 e)

private theorem ec99905_7019_1_392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_7019_1_144 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 ec99905_7019_1_109) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_353 e ec99905_7019_1_109 (ec99905_7019_1_144 e) (ec99905_7019_1_335 e) (ec99905_7019_1_384 e)

private theorem ec99905_7019_1_393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (ec99905_7019_1_144 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 ec99905_7019_1_109) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e ec99905_7019_1_109 (ec99905_7019_1_144 e) (ec99905_7019_1_335 e) (ec99905_7019_1_384 e)

private theorem ec99905_7019_1_394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 6619135999)) ec99905_7019_1_297) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_361 e ec99905_7019_1_297 Bool.false (nat_lit 6619135999) (ec99905_7019_1_387 e)

private theorem ec99905_7019_1_395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_7019_1_21 e)) ec99905_7019_1_210 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_144 e) (ec99905_7019_1_21 e))) (Nat.add ec99905_7019_1_205 ec99905_7019_1_210) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_7019_1_354 e) (ec99905_7019_1_144 e) (ec99905_7019_1_21 e) ec99905_7019_1_205 ec99905_7019_1_210 (ec99905_7019_1_392 e)

private theorem ec99905_7019_1_396 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_99 (ec99905_7019_1_332 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_99 (ec99905_7019_1_172 e) (ec99905_7019_1_332 e) (ec99905_7019_1_391 e)

private theorem ec99905_7019_1_397 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_7019_1_172 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 ec99905_7019_1_99) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_353 e ec99905_7019_1_99 (ec99905_7019_1_172 e) (ec99905_7019_1_332 e) (ec99905_7019_1_391 e)

private theorem ec99905_7019_1_398 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (ec99905_7019_1_172 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 ec99905_7019_1_99) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e ec99905_7019_1_99 (ec99905_7019_1_172 e) (ec99905_7019_1_332 e) (ec99905_7019_1_391 e)

private theorem ec99905_7019_1_399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_274 e) ec99905_7019_1_130) ec99905_7019_1_254 → @LE.le Real Real.instLE (ec99905_7019_1_172 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_274 e) ec99905_7019_1_130) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_203 ec99905_7019_1_254) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_359 e (ec99905_7019_1_172 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_274 e) ec99905_7019_1_130) ec99905_7019_1_203 ec99905_7019_1_254 (ec99905_7019_1_397 e)

private theorem ec99905_7019_1_400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_93 (ec99905_7019_1_321 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_93 (ec99905_7019_1_129 e) (ec99905_7019_1_321 e) (ec99905_7019_1_396 e)

private theorem ec99905_7019_1_401 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_7019_1_129 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 ec99905_7019_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_353 e ec99905_7019_1_93 (ec99905_7019_1_129 e) (ec99905_7019_1_321 e) (ec99905_7019_1_396 e)

private theorem ec99905_7019_1_402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (ec99905_7019_1_129 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 ec99905_7019_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e ec99905_7019_1_93 (ec99905_7019_1_129 e) (ec99905_7019_1_321 e) (ec99905_7019_1_396 e)

private theorem ec99905_7019_1_403 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) ec99905_7019_1_57 ec99905_7019_1_174 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_129 e) ec99905_7019_1_57) (Nat.add ec99905_7019_1_202 ec99905_7019_1_174) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_366 e (ec99905_7019_1_129 e) ec99905_7019_1_57 ec99905_7019_1_202 ec99905_7019_1_174 (ec99905_7019_1_402 e)

private theorem ec99905_7019_1_404 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (ec99905_7019_1_147 e) ec99905_7019_1_200 → @Eq Real (ec99905_7019_1_147 e) (ec99905_7019_1_129 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_201 ec99905_7019_1_200) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_360 e (ec99905_7019_1_129 e) (ec99905_7019_1_147 e) ec99905_7019_1_201 ec99905_7019_1_200 (ec99905_7019_1_401 e)

private theorem ec99905_7019_1_405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_7019_1_147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 ec99905_7019_1_83) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_353 e ec99905_7019_1_83 (ec99905_7019_1_147 e) (ec99905_7019_1_318 e) (ec99905_7019_1_400 e)

private theorem ec99905_7019_1_406 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_83 (ec99905_7019_1_318 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_83 (ec99905_7019_1_147 e) (ec99905_7019_1_318 e) (ec99905_7019_1_400 e)

private theorem ec99905_7019_1_407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (ec99905_7019_1_147 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 ec99905_7019_1_83) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e ec99905_7019_1_83 (ec99905_7019_1_147 e) (ec99905_7019_1_318 e) (ec99905_7019_1_400 e)

private theorem ec99905_7019_1_408 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_7019_1_220 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 101) (ec99905_7019_1_188 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_214 ec99905_7019_1_237) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_382 e (ec99905_7019_1_362 e (ec99905_7019_1_188 e) ec99905_7019_1_230 (nat_lit 101) (ec99905_7019_1_355 e ec99905_7019_1_154 (ec99905_7019_1_188 e) (ec99905_7019_1_348 e) (ec99905_7019_1_373 e)))

private theorem ec99905_7019_1_409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_214 ec99905_7019_1_237) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_408 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_7019_1_184 e) ec99905_7019_1_23 ((by decide +kernel))).2.2.1

private theorem ec99905_7019_1_410 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (ec99905_7019_1_51 e) ec99905_7019_1_228 → @LE.le Real Real.instLE (ec99905_7019_1_147 e) (ec99905_7019_1_51 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_199 ec99905_7019_1_228) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_359 e (ec99905_7019_1_147 e) (ec99905_7019_1_51 e) ec99905_7019_1_199 ec99905_7019_1_228 (ec99905_7019_1_405 e)

private theorem ec99905_7019_1_411 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (ec99905_7019_1_274 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 ec99905_7019_1_61) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e ec99905_7019_1_61 (ec99905_7019_1_274 e) (ec99905_7019_1_281 e) (ec99905_7019_1_406 e)

private theorem ec99905_7019_1_412 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_61 (ec99905_7019_1_281 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_61 (ec99905_7019_1_274 e) (ec99905_7019_1_281 e) (ec99905_7019_1_406 e)

private theorem ec99905_7019_1_413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_7019_1_274 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 ec99905_7019_1_61) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_353 e ec99905_7019_1_61 (ec99905_7019_1_274 e) (ec99905_7019_1_281 e) (ec99905_7019_1_406 e)

private theorem ec99905_7019_1_414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 6553599)) ec99905_7019_1_286) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_361 e ec99905_7019_1_286 Bool.false (nat_lit 6553599) (ec99905_7019_1_409 e)

private theorem ec99905_7019_1_415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_7019_1_145 e) (ec99905_7019_1_71 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_226 ec99905_7019_1_218) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_360 e (ec99905_7019_1_71 e) (ec99905_7019_1_145 e) ec99905_7019_1_226 ec99905_7019_1_218 (ec99905_7019_1_364 e (ec99905_7019_1_50 e) ec99905_7019_1_222 (nat_lit 1000) (ec99905_7019_1_353 e ec99905_7019_1_146 (ec99905_7019_1_50 e) (ec99905_7019_1_346 e) (ec99905_7019_1_376 e))) (ec99905_7019_1_355 e ec99905_7019_1_131 (ec99905_7019_1_145 e) (ec99905_7019_1_341 e) (ec99905_7019_1_377 e))

private theorem ec99905_7019_1_416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_226 ec99905_7019_1_218) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_415 e (ec99905_7019_1_112 e)

private theorem ec99905_7019_1_417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_37 (ec99905_7019_1_249 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_37 ec99905_7019_1_124 (ec99905_7019_1_249 e) (ec99905_7019_1_412 e)

private theorem ec99905_7019_1_418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) ec99905_7019_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 ec99905_7019_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e ec99905_7019_1_37 ec99905_7019_1_124 (ec99905_7019_1_249 e) (ec99905_7019_1_412 e)

private theorem ec99905_7019_1_419 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_7019_1_124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 ec99905_7019_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_353 e ec99905_7019_1_37 ec99905_7019_1_124 (ec99905_7019_1_249 e) (ec99905_7019_1_412 e)

private theorem ec99905_7019_1_420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) ec99905_7019_1_130 ec99905_7019_1_192 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_274 e) ec99905_7019_1_130) (Nat.add ec99905_7019_1_191 ec99905_7019_1_192) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_366 e (ec99905_7019_1_274 e) ec99905_7019_1_130 ec99905_7019_1_191 ec99905_7019_1_192 (ec99905_7019_1_411 e)

private theorem ec99905_7019_1_421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_220 e) (ec99905_7019_1_170 e)) ec99905_7019_1_259 → @Eq Real (ec99905_7019_1_274 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_220 e) (ec99905_7019_1_170 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_190 ec99905_7019_1_259) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_365 e (ec99905_7019_1_274 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_220 e) (ec99905_7019_1_170 e)) ec99905_7019_1_190 ec99905_7019_1_259 (ec99905_7019_1_413 e)

private theorem ec99905_7019_1_422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 19857407)) ec99905_7019_1_285) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_361 e ec99905_7019_1_285 Bool.false (nat_lit 19857407) (ec99905_7019_1_416 e)

private theorem ec99905_7019_1_423 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_7019_1_124) (Nat.mul (nat_lit 1) ec99905_7019_1_186) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_362 e ec99905_7019_1_124 ec99905_7019_1_186 (nat_lit 1) (ec99905_7019_1_418 e)

private theorem ec99905_7019_1_424 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_7019_1_124)) (Nat.mul (nat_lit 100) ec99905_7019_1_185) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_364 e ec99905_7019_1_124 ec99905_7019_1_185 (nat_lit 100) (ec99905_7019_1_419 e)

private theorem ec99905_7019_1_425 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_7019_1_142 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 ec99905_7019_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_353 e ec99905_7019_1_24 (ec99905_7019_1_142 e) (ec99905_7019_1_207 e) (ec99905_7019_1_417 e)

private theorem ec99905_7019_1_426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (ec99905_7019_1_142 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 ec99905_7019_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e ec99905_7019_1_24 (ec99905_7019_1_142 e) (ec99905_7019_1_207 e) (ec99905_7019_1_417 e)

private theorem ec99905_7019_1_427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_24 (ec99905_7019_1_207 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_24 (ec99905_7019_1_142 e) (ec99905_7019_1_207 e) (ec99905_7019_1_417 e)

private theorem ec99905_7019_1_428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_8 ec99905_7019_1_74 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_8 (ec99905_7019_1_170 e) ec99905_7019_1_74 (ec99905_7019_1_427 e)

private theorem ec99905_7019_1_429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (ec99905_7019_1_170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 ec99905_7019_1_8) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e ec99905_7019_1_8 (ec99905_7019_1_170 e) ec99905_7019_1_74 (ec99905_7019_1_427 e)

private theorem ec99905_7019_1_430 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_7019_1_170 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 ec99905_7019_1_8) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_353 e ec99905_7019_1_8 (ec99905_7019_1_170 e) ec99905_7019_1_74 (ec99905_7019_1_427 e)

private theorem ec99905_7019_1_431 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) ec99905_7019_1_45 ec99905_7019_1_176 → @LT.lt Real Real.instLT ec99905_7019_1_132 ec99905_7019_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_189 ec99905_7019_1_176) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_358 e ec99905_7019_1_132 ec99905_7019_1_45 ec99905_7019_1_189 ec99905_7019_1_176 (ec99905_7019_1_424 e)

private theorem ec99905_7019_1_432 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (ec99905_7019_1_21 e) ec99905_7019_1_212 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_142 e) (ec99905_7019_1_21 e)) (Nat.add ec99905_7019_1_182 ec99905_7019_1_212) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_366 e (ec99905_7019_1_142 e) (ec99905_7019_1_21 e) ec99905_7019_1_182 ec99905_7019_1_212 (ec99905_7019_1_426 e)

private theorem ec99905_7019_1_433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_7019_1_51 e)) ec99905_7019_1_232 → @Eq Real (ec99905_7019_1_142 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_7019_1_51 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_181 ec99905_7019_1_232) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_365 e (ec99905_7019_1_142 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_7019_1_51 e)) ec99905_7019_1_181 ec99905_7019_1_232 (ec99905_7019_1_425 e)

private theorem ec99905_7019_1_434 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_7019_1_144 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec99905_7019_1_51 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_229 ec99905_7019_1_206) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_360 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec99905_7019_1_51 e)) (ec99905_7019_1_144 e) ec99905_7019_1_229 ec99905_7019_1_206 (ec99905_7019_1_364 e (ec99905_7019_1_51 e) ec99905_7019_1_225 (nat_lit 20) (ec99905_7019_1_353 e ec99905_7019_1_150 (ec99905_7019_1_51 e) (ec99905_7019_1_347 e) (ec99905_7019_1_374 e))) (ec99905_7019_1_393 e)

private theorem ec99905_7019_1_435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_229 ec99905_7019_1_206) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_434 e (ec99905_7019_1_107 e).2.1

private theorem ec99905_7019_1_436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_7019_1_32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_353 e (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835680921004699472739696640)) (ec99905_7019_1_428 e)

private theorem ec99905_7019_1_437 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) ec99905_7019_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835680921004699472739696640)) (ec99905_7019_1_428 e)

private theorem ec99905_7019_1_438 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_142 e) (ec99905_7019_1_21 e)) ec99905_7019_1_257 → @Eq Real (ec99905_7019_1_170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_142 e) (ec99905_7019_1_21 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_178 ec99905_7019_1_257) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_365 e (ec99905_7019_1_170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_142 e) (ec99905_7019_1_21 e)) ec99905_7019_1_178 ec99905_7019_1_257 (ec99905_7019_1_430 e)

private theorem ec99905_7019_1_439 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 6553599)) ec99905_7019_1_282) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_361 e ec99905_7019_1_282 Bool.false (nat_lit 6553599) (ec99905_7019_1_435 e)

private theorem ec99905_7019_1_440 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_7019_1_32)) (Nat.mul (nat_lit 18446744073709551616) ec99905_7019_1_171) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_364 e ec99905_7019_1_32 ec99905_7019_1_171 (nat_lit 18446744073709551616) (ec99905_7019_1_436 e)

private theorem ec99905_7019_1_441 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_7019_1_32) (Nat.mul (nat_lit 1048576) ec99905_7019_1_169) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_367 e (nat_lit 1048576) (ec99905_7019_1_437 e)

private theorem ec99905_7019_1_442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_7019_1_32) (Nat.mul (nat_lit 70) ec99905_7019_1_169) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_367 e (nat_lit 70) (ec99905_7019_1_437 e)

private theorem ec99905_7019_1_443 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_295 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_284 ec99905_7019_1_295) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_363 e ec99905_7019_1_284 ec99905_7019_1_295 Bool.false Bool.false (ec99905_7019_1_439 e)

private theorem ec99905_7019_1_444 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_7019_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add (nat_lit 0) ec99905_7019_1_169) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_358 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_7019_1_32 (nat_lit 0) ec99905_7019_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_7019_1_354 e)) (ec99905_7019_1_437 e)

private theorem ec99905_7019_1_445 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add (nat_lit 0) ec99905_7019_1_169) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_444 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_7019_1_446 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (ec99905_7019_1_129 e) ec99905_7019_1_202 → @LT.lt Real Real.instLT ec99905_7019_1_58 (ec99905_7019_1_129 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_179 ec99905_7019_1_202) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_358 e ec99905_7019_1_58 (ec99905_7019_1_129 e) ec99905_7019_1_179 ec99905_7019_1_202 (ec99905_7019_1_440 e)

private theorem ec99905_7019_1_447 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_7019_1_147 e) (ec99905_7019_1_51 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_199 ec99905_7019_1_228) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_410 e (ec99905_7019_1_375 e)

private theorem ec99905_7019_1_448 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_199 ec99905_7019_1_228) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_447 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_7019_1_137 e) (ec99905_7019_1_31 e) (ec99905_7019_1_14 e ec_h0) (ec99905_7019_1_139 e))

private theorem ec99905_7019_1_449 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_301 ec99905_7019_1_298) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_380 e (ec99905_7019_1_394 e)

private theorem ec99905_7019_1_450 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 1208920230251174840389730303)) ec99905_7019_1_175) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_361 e ec99905_7019_1_175 Bool.true (nat_lit 1208920230251174840389730303) (ec99905_7019_1_445 e)

private theorem ec99905_7019_1_451 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_7019_1_279) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_361 e ec99905_7019_1_279 Bool.false (nat_lit 65535999) (ec99905_7019_1_448 e ec_h0)

private theorem ec99905_7019_1_452 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_144 e) (ec99905_7019_1_21 e))) (Nat.add ec99905_7019_1_205 ec99905_7019_1_210) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_395 e (ec99905_7019_1_383 e)

private theorem ec99905_7019_1_453 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (ec99905_7019_1_172 e) ec99905_7019_1_204 → @Eq Real (ec99905_7019_1_172 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_144 e) (ec99905_7019_1_21 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_277 ec99905_7019_1_204) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_360 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_144 e) (ec99905_7019_1_21 e)) (ec99905_7019_1_172 e) ec99905_7019_1_277 ec99905_7019_1_204 (ec99905_7019_1_452 e)

private theorem ec99905_7019_1_454 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_7019_1_142 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_7019_1_51 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_181 ec99905_7019_1_232) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_433 e (ec99905_7019_1_362 e (ec99905_7019_1_51 e) ec99905_7019_1_228 (nat_lit 10) (ec99905_7019_1_375 e))

private theorem ec99905_7019_1_455 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_181 ec99905_7019_1_232) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_454 e (ec99905_7019_1_105 e).2.1

private theorem ec99905_7019_1_456 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 6553599)) ec99905_7019_1_276) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_361 e ec99905_7019_1_276 Bool.false (nat_lit 6553599) (ec99905_7019_1_455 e)

private theorem ec99905_7019_1_457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_280 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_278 ec99905_7019_1_280) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_363 e ec99905_7019_1_278 ec99905_7019_1_280 Bool.false Bool.false (ec99905_7019_1_456 e)

private theorem ec99905_7019_1_458 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_220 e) (ec99905_7019_1_170 e)) (Nat.add ec99905_7019_1_213 ec99905_7019_1_173) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_381 e (ec99905_7019_1_429 e)

private theorem ec99905_7019_1_459 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_142 e) (ec99905_7019_1_21 e)) (Nat.add ec99905_7019_1_182 ec99905_7019_1_212) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_432 e (ec99905_7019_1_385 e)

private theorem ec99905_7019_1_460 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_7019_1_147 e) (ec99905_7019_1_129 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_201 ec99905_7019_1_200) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_404 e (ec99905_7019_1_407 e)

private theorem ec99905_7019_1_461 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_201 ec99905_7019_1_200) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_460 e (ec99905_7019_1_136 e).2

private theorem ec99905_7019_1_462 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_7019_1_258) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_361 e ec99905_7019_1_258 Bool.false (nat_lit 65535999) (ec99905_7019_1_461 e)

private theorem ec99905_7019_1_463 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_287 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_260 ec99905_7019_1_287) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_363 e ec99905_7019_1_260 ec99905_7019_1_287 Bool.false Bool.false (ec99905_7019_1_462 e)

private theorem ec99905_7019_1_464 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_274 e) ec99905_7019_1_130) (Nat.add ec99905_7019_1_191 ec99905_7019_1_192) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_420 e (ec99905_7019_1_423 e)

private theorem ec99905_7019_1_465 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_7019_1_58 (ec99905_7019_1_129 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_179 ec99905_7019_1_202) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_446 e (ec99905_7019_1_402 e)

private theorem ec99905_7019_1_466 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_129 e) ec99905_7019_1_57) (Nat.add ec99905_7019_1_202 ec99905_7019_1_174) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_403 e (ec99905_7019_1_441 e)

private theorem ec99905_7019_1_467 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_284 ec99905_7019_1_295) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_443 e (ec99905_7019_1_414 e)

private theorem ec99905_7019_1_468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_7019_1_172 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_144 e) (ec99905_7019_1_21 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_277 ec99905_7019_1_204) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_453 e (ec99905_7019_1_398 e)

private theorem ec99905_7019_1_469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_277 ec99905_7019_1_204) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_468 e ((ec99905_7019_1_155 e).2.2.2.2.2.2.1 (ec99905_7019_1_288 e ec_h0))

private theorem ec99905_7019_1_470 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_322 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_320 ec99905_7019_1_322) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_363 e ec99905_7019_1_320 ec99905_7019_1_322 Bool.false Bool.false (ec99905_7019_1_467 e)

private theorem ec99905_7019_1_471 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 6553599)) ec99905_7019_1_312) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_361 e ec99905_7019_1_312 Bool.false (nat_lit 6553599) (ec99905_7019_1_469 e ec_h0)

private theorem ec99905_7019_1_472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_7019_1_132 ec99905_7019_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_189 ec99905_7019_1_176) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_431 e (ec99905_7019_1_442 e)

private theorem ec99905_7019_1_473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_189 ec99905_7019_1_176) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_472 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec99905_7019_1_474 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec99905_7019_1_248) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_361 e ec99905_7019_1_248 Bool.true (nat_lit 65535) (ec99905_7019_1_473 e)

private theorem ec99905_7019_1_475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_183 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_250 ec99905_7019_1_183) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_363 e ec99905_7019_1_250 ec99905_7019_1_183 Bool.true Bool.true (ec99905_7019_1_474 e)

private theorem ec99905_7019_1_476 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_7019_1_145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_129 e) ec99905_7019_1_57) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_219 ec99905_7019_1_251) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_358 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_7019_1_145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_129 e) ec99905_7019_1_57) ec99905_7019_1_219 ec99905_7019_1_251 (ec99905_7019_1_364 e (ec99905_7019_1_145 e) ec99905_7019_1_217 (nat_lit 65536) (ec99905_7019_1_353 e ec99905_7019_1_131 (ec99905_7019_1_145 e) (ec99905_7019_1_341 e) (ec99905_7019_1_377 e))) (ec99905_7019_1_466 e)

private theorem ec99905_7019_1_477 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_219 ec99905_7019_1_251) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_476 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_7019_1_129 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_7019_1_30 e) ec99905_7019_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1)

private theorem ec99905_7019_1_478 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 302)) ec99905_7019_1_310) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_361 e ec99905_7019_1_310 Bool.true (nat_lit 302) (ec99905_7019_1_477 e)

private theorem ec99905_7019_1_479 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_7019_1_274 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_220 e) (ec99905_7019_1_170 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_190 ec99905_7019_1_259) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_421 e (ec99905_7019_1_458 e)

private theorem ec99905_7019_1_480 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_179 ec99905_7019_1_202) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_465 e (ec99905_7019_1_390 e ec_h0)

private theorem ec99905_7019_1_481 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_313 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_311 ec99905_7019_1_313) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_363 e ec99905_7019_1_311 ec99905_7019_1_313 Bool.true Bool.false (ec99905_7019_1_478 e)

private theorem ec99905_7019_1_482 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 65535696)) ec99905_7019_1_252) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_361 e ec99905_7019_1_252 Bool.true (nat_lit 65535696) (ec99905_7019_1_480 e ec_h0)

private theorem ec99905_7019_1_483 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_309 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_255 ec99905_7019_1_309) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_363 e ec99905_7019_1_255 ec99905_7019_1_309 Bool.true Bool.false (ec99905_7019_1_482 e ec_h0)

private theorem ec99905_7019_1_484 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_7019_1_172 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_274 e) ec99905_7019_1_130) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_203 ec99905_7019_1_254) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_399 e (ec99905_7019_1_464 e)

private theorem ec99905_7019_1_485 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_7019_1_170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_142 e) (ec99905_7019_1_21 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_178 ec99905_7019_1_257) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_438 e (ec99905_7019_1_459 e)

private theorem ec99905_7019_1_486 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_278 ec99905_7019_1_280) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_457 e (ec99905_7019_1_451 e ec_h0)

private theorem ec99905_7019_1_487 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_178 ec99905_7019_1_257) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_485 e ((ec99905_7019_1_156 e).2.2.2.2.2.2.1 (ec99905_7019_1_289 e ec_h0))

private theorem ec99905_7019_1_488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_260 ec99905_7019_1_287) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_463 e (ec99905_7019_1_422 e)

private theorem ec99905_7019_1_489 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 6553599)) ec99905_7019_1_299) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_361 e ec99905_7019_1_299 Bool.false (nat_lit 6553599) (ec99905_7019_1_487 e ec_h0)

private theorem ec99905_7019_1_490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_333 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_316 ec99905_7019_1_333) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_363 e ec99905_7019_1_316 ec99905_7019_1_333 Bool.false Bool.true (ec99905_7019_1_486 e ec_h0)

private theorem ec99905_7019_1_491 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_307 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_302 ec99905_7019_1_307) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_363 e ec99905_7019_1_302 ec99905_7019_1_307 Bool.false Bool.false (ec99905_7019_1_489 e ec_h0)

private theorem ec99905_7019_1_492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_320 ec99905_7019_1_322) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_470 e (ec99905_7019_1_449 e)

private theorem ec99905_7019_1_493 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_250 ec99905_7019_1_183) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_475 e (ec99905_7019_1_450 e)

private theorem ec99905_7019_1_494 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_317 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_296 ec99905_7019_1_317) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_363 e ec99905_7019_1_296 ec99905_7019_1_317 Bool.true Bool.false (ec99905_7019_1_493 e)

private theorem ec99905_7019_1_495 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_311 ec99905_7019_1_313) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_481 e (ec99905_7019_1_471 e ec_h0)

private theorem ec99905_7019_1_496 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_296 ec99905_7019_1_317) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_494 e (ec99905_7019_1_488 e)

private theorem ec99905_7019_1_497 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_343 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_334 ec99905_7019_1_343) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_363 e ec99905_7019_1_334 ec99905_7019_1_343 Bool.true Bool.false (ec99905_7019_1_496 e)

private theorem ec99905_7019_1_498 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_316 ec99905_7019_1_333) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_490 e ec_h0 (ec99905_7019_1_495 e ec_h0)

private theorem ec99905_7019_1_499 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_342 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_344 ec99905_7019_1_342) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_363 e ec99905_7019_1_344 ec99905_7019_1_342 Bool.true Bool.true (ec99905_7019_1_498 e ec_h0)

private theorem ec99905_7019_1_500 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_334 ec99905_7019_1_343) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_497 e (ec99905_7019_1_492 e)

private theorem ec99905_7019_1_501 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_370 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_368 ec99905_7019_1_370) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_363 e ec99905_7019_1_368 ec99905_7019_1_370 Bool.true Bool.true (ec99905_7019_1_500 e)

private theorem ec99905_7019_1_502 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_292 e) (Nat.add (nat_lit 0) ec99905_7019_1_60) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_351 e ec_h0

private theorem ec99905_7019_1_503 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_7019_1_304 e) (ec99905_7019_1_162 e)) → @LT.lt Real Real.instLT (ec99905_7019_1_162 e) (ec99905_7019_1_304 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_7019_1_304 e) (ec99905_7019_1_162 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_7019_1_304 e) (ec99905_7019_1_162 e) h

private theorem ec99905_7019_1_504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_7019_1_304 e) (ec99905_7019_1_162 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_7019_1_304 e) (ec99905_7019_1_162 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) (Nat.add ec99905_7019_1_368 ec99905_7019_1_370) (ec99905_7019_1_501 e (ec99905_7019_1_499 e ec_h0 (ec99905_7019_1_363 e ec99905_7019_1_323 ec99905_7019_1_319 Bool.false Bool.true (ec99905_7019_1_491 e ec_h0 (ec99905_7019_1_361 e ec99905_7019_1_306 Bool.false (nat_lit 6553599) (ec99905_7019_1_479 e ((ec99905_7019_1_256 e).2.2.2.2.2.2.2.2.2.2.1 ((ec99905_7019_1_256 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_7019_1_216 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_7019_1_216 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_7019_1_304 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_7019_1_216 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_7019_1_246 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_7019_1_304 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_7019_1_223 e (ec99905_7019_1_246 e)).2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e) (ec99905_7019_1_86 ec99905_7019_1_180) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_7019_1_246 e) (nat_lit 0) (ec99905_7019_1_28 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_7019_1_292 e)) (ec99905_7019_1_291 e (nat_lit 1) (ec99905_7019_1_246 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_7019_1_336 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec99905_7019_1_303 e ec99905_7019_1_180 Bool.false Bool.false (ec99905_7019_1_502 e ec_h0) (ec99905_7019_1_303 e ec99905_7019_1_148 Bool.false Bool.false (ec99905_7019_1_502 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_7019_1_292 e) (ec99905_7019_1_245 e) (ec99905_7019_1_246 e) ec99905_7019_1_116 ec99905_7019_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_7019_1_292 e) (ec99905_7019_1_163 e) (ec99905_7019_1_163 e) ec99905_7019_1_66 ec99905_7019_1_66 (ec99905_7019_1_337 e) (ec99905_7019_1_337 e)) (ec99905_7019_1_290 e (nat_lit 1) (ec99905_7019_1_246 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_7019_1_336 e)) (ec99905_7019_1_243 e)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_7019_1_162 e) (ec99905_7019_1_304 e) ((ec99905_7019_1_155 e).1 (ec99905_7019_1_42 e ec99905_7019_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 10))).1 (ec99905_7019_1_123 e ec_h0)) (ec99905_7019_1_503 e h)))) (ec99905_7019_1_289 e ec_h0)))))) (ec99905_7019_1_483 e ec_h0 (ec99905_7019_1_361 e ec99905_7019_1_305 Bool.false (nat_lit 6553599) (ec99905_7019_1_484 e (ec99905_7019_1_19 (nat_lit 1) (ec99905_7019_1_162 e) (ec99905_7019_1_261 e) (ec99905_7019_1_288 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e) (Nat.add ec99905_7019_1_143 ec99905_7019_1_161) (ec99905_7019_1_162 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_7019_1_261 e)) (ec99905_7019_1_53 ec99905_7019_1_5) (Nat.mul (nat_lit 2) ec99905_7019_1_59) (ec99905_7019_1_328 e ec99905_7019_1_5 (ec99905_7019_1_162 e) (ec99905_7019_1_275 e) (ec99905_7019_1_369 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_7019_1_327 e) (ec99905_7019_1_261 e) ec99905_7019_1_59 (nat_lit 2) (ec99905_7019_1_331 e (nat_lit 1) (ec99905_7019_1_261 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_7019_1_371 e))) (nat_lit 0) ((by decide +kernel)) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_7019_1_327 e) ec99905_7019_1_143 ec99905_7019_1_161 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_7019_1_327 e) (ec99905_7019_1_162 e) (ec99905_7019_1_304 e) ec99905_7019_1_80 ec99905_7019_1_89 (ec99905_7019_1_331 e ec99905_7019_1_5 (ec99905_7019_1_162 e) (ec99905_7019_1_275 e) (ec99905_7019_1_369 e)) (ec99905_7019_1_328 e ec99905_7019_1_22 (ec99905_7019_1_304 e) (ec99905_7019_1_308 e) (ec99905_7019_1_329 e)) (ec99905_7019_1_503 e h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_7019_1_327 e) (ec99905_7019_1_304 e) (ec99905_7019_1_315 e) ec99905_7019_1_96 ec99905_7019_1_118 (ec99905_7019_1_331 e ec99905_7019_1_22 (ec99905_7019_1_304 e) (ec99905_7019_1_308 e) (ec99905_7019_1_329 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_7019_1_327 e) (ec99905_7019_1_261 e) (ec99905_7019_1_261 e) ec99905_7019_1_68 ec99905_7019_1_68 (ec99905_7019_1_372 e) (ec99905_7019_1_372 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_7019_1_216 e) (ec99905_7019_1_246 e) (ec99905_7019_1_245 e) (ec99905_7019_1_304 e) (ec99905_7019_1_315 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_7019_1_304 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec99905_7019_1_216 e) (ec99905_7019_1_163 e) (ec99905_7019_1_163 e) (ec99905_7019_1_261 e) (ec99905_7019_1_261 e) (ec99905_7019_1_270 e) (ec99905_7019_1_270 e)) (ec99905_7019_1_243 e)))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma threshold_le :
    e.setup.threshold e.quota ≤ (e.k:ℝ)^20*e.ℓ := by
  change (((e.s:ℝ)^3)^10)^101 * (e.quota + e.quota) ≤ _
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_7019_1_304 e) (ec99905_7019_1_162 e)) (ec99905_7019_1_504 e ec_h0)))

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Good
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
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

variable {f : Paths w} {M : Matrix e.B e.B ℂ} {v : e.Tray} {T : Finset e.SampleIdx}
  {X : e.Points}

private theorem ec12990_2713_1_3 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 4)

private theorem ec12990_2713_1_14 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale e ec_h0

private theorem ec12990_2713_1_22 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2713_1_14 e ec_h0).1

private theorem ec12990_2713_1_23 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2713_1_14 e ec_h0).2

private theorem ec12990_2713_1_26 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2713_1_23 e ec_h0).1

private theorem ec12990_2713_1_27 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2713_1_23 e ec_h0).2

private theorem ec12990_2713_1_34 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec12990_2713_1_70 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LE.le Real Real.instLE (ec12990_2713_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec12990_2713_1_49 e)

private theorem ec12990_2713_1_79 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel))

private theorem ec12990_2713_1_83 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec12990_2713_1_73 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec12990_2713_1_73 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec12990_2713_1_73

private theorem ec12990_2713_1_141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_20 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2713_1_45 (ec12990_2713_1_20 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec12990_2713_1_27 e ec_h0)

private theorem ec12990_2713_1_143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_52 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_52 e) ec12990_2713_1_35)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_52 e) ec12990_2713_1_35)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_2713_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_52 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_52 e) → @LE.le Real Real.instLE (ec12990_2713_1_52 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_52 e) ec12990_2713_1_35) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec12990_2713_1_52 e) ec12990_2713_1_35 ((by decide +kernel))).2

private theorem ec12990_2713_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_36)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_2713_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LE.le Real Real.instLE (ec12990_2713_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_36) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_2713_1_70 e ec12990_2713_1_36 ((by decide +kernel))).2

private theorem ec12990_2713_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_41)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_41)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_2713_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LE.le Real Real.instLE (ec12990_2713_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_41) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_2713_1_70 e ec12990_2713_1_41 ((by decide +kernel))).2

private theorem ec12990_2713_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_35)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_35)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_2713_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LE.le Real Real.instLE (ec12990_2713_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_35) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_2713_1_70 e ec12990_2713_1_35 ((by decide +kernel))).2

private theorem ec12990_2713_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_35)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_2713_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_49 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_2713_1_146 e).2.1

private theorem ec12990_2713_1_168 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec12990_2713_1_158)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec12990_2713_1_158)) ec12990_2713_1_158) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec12990_2713_1_158

private theorem ec12990_2713_1_169 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec12990_2713_1_158) :=
  ec12990_2713_1_168.1

private theorem ec12990_2713_1_192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_2713_1_179 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec12990_2713_1_179 e))) (ec12990_2713_1_179 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec12990_2713_1_179 e)

private theorem ec12990_2713_1_196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec12990_2713_1_179 e))) (ec12990_2713_1_179 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_2713_1_192 e).2

private theorem ec12990_2713_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_2713_1_179 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_2713_1_192 e).1

private theorem ec12990_2713_1_213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LT.lt Real Real.instLT (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LE.le Real Real.instLE (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_189 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_189 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)

private theorem ec12990_2713_1_214 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_187 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_187 e) (ec12990_2713_1_20 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_187 e) → @LT.lt Real Real.instLT (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_187 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_2713_1_187 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_187 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_2713_1_187 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_187 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_187 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_187 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_187 e) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_187 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2713_1_187 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_187 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2713_1_187 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_187 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_187 e) → @LE.le Real Real.instLE (ec12990_2713_1_187 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_187 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_187 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_187 e) (ec12990_2713_1_20 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_187 e) (ec12990_2713_1_20 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_187 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_187 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_187 e) (ec12990_2713_1_20 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_187 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec12990_2713_1_187 e) (ec12990_2713_1_20 e)

private theorem ec12990_2713_1_216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_183 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_183 e) → @LT.lt Real Real.instLT (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_2713_1_183 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_2713_1_183 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_183 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_183 e) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2713_1_183 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2713_1_183 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_183 e) → @LE.le Real Real.instLE (ec12990_2713_1_183 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_183 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_183 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec12990_2713_1_183 e) (ec12990_2713_1_20 e)

private theorem ec12990_2713_1_227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LE.le Real Real.instLE (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_189 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_189 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_2713_1_213 e).2.2.2.2

private theorem ec12990_2713_1_309 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266

private theorem ec12990_2713_1_310 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266 ec12990_2713_1_39 ec12990_2713_1_266 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266

private theorem ec12990_2713_1_311 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266

private theorem ec12990_2713_1_323 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2713_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2713_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec12990_2713_1_312

private theorem ec12990_2713_1_324 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2713_1_312 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2713_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec12990_2713_1_312

private theorem ec12990_2713_1_366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_194 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_49 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec12990_2713_1_194 e) (ec12990_2713_1_49 e) (ec12990_2713_1_26 e ec_h0) (ec12990_2713_1_197 e)

private theorem ec12990_2713_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_49 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_194 e) (ec12990_2713_1_49 e) (ec12990_2713_1_197 e) (ec12990_2713_1_26 e ec_h0)

private theorem ec12990_2713_1_383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e) ec12990_2713_1_59 (ec12990_2713_1_357 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e)

private theorem ec12990_2713_1_387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e)

private theorem ec12990_2713_1_392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_59 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e)

private theorem ec12990_2713_1_394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_59 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e)

private theorem ec12990_2713_1_395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_391 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_391 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_2713_1_391 e)

private theorem ec12990_2713_1_407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec12990_2713_1_259 e) (ec12990_2713_1_246 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_259 e) (ec12990_2713_1_246 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec12990_2713_1_259 e) (ec12990_2713_1_246 e)

private theorem ec12990_2713_1_433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_244 e) ec12990_2713_1_177) (ec12990_2713_1_244 e) Bool.false (nat_lit 1) (nat_lit 4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec12990_2713_1_244 e) ec12990_2713_1_177 Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec12990_2713_1_164 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))

private theorem ec12990_2713_1_435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_33 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e)

private theorem ec12990_2713_1_436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e) ec12990_2713_1_33 (ec12990_2713_1_422 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e)

private theorem ec12990_2713_1_438 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_33 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e)

private theorem ec12990_2713_1_449 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_84 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e)

private theorem ec12990_2713_1_450 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_84 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e)

private theorem ec12990_2713_1_453 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e) ec12990_2713_1_84 (ec12990_2713_1_439 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e)

private theorem ec12990_2713_1_454 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e)

private theorem ec12990_2713_1_456 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_455 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_455 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_455 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_2713_1_455 e)

private theorem ec12990_2713_1_457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_455 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_455 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_455 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_2713_1_455 e)

private theorem ec12990_2713_1_460 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_455 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_455 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_2713_1_455 e)

private theorem ec12990_2713_1_461 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_455 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_455 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_2713_1_455 e)

private theorem ec12990_2713_1_462 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_455 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_455 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_2713_1_455 e)

private theorem ec12990_2713_1_464 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_455 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_455 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_455 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_2713_1_455 e)

private theorem ec12990_2713_1_484 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_2713_1_30 (ec12990_2713_1_474 e) ec12990_2713_1_30 (ec12990_2713_1_474 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec12990_2713_1_30 (ec12990_2713_1_474 e)

private theorem ec12990_2713_1_486 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_2713_1_30 (ec12990_2713_1_474 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec12990_2713_1_30 (ec12990_2713_1_474 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_30 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec12990_2713_1_30 (ec12990_2713_1_474 e)

private theorem ec12990_2713_1_487 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_2713_1_30 (ec12990_2713_1_474 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec12990_2713_1_30 (ec12990_2713_1_474 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_30 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec12990_2713_1_30 (ec12990_2713_1_474 e)

private theorem ec12990_2713_1_489 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_2713_1_485 e)

private theorem ec12990_2713_1_491 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_485 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec12990_2713_1_485 e)

private theorem ec12990_2713_1_504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2713_1_213 e).1 ((ec12990_2713_1_146 e).1 (ec12990_2713_1_367 e ec_h0)) (ec12990_2713_1_141 e ec_h0)

private theorem ec12990_2713_1_506 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266 ec12990_2713_1_18 ec12990_2713_1_113 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266 ec12990_2713_1_18 ec12990_2713_1_170 ec12990_2713_1_113 ec12990_2713_1_310

private theorem ec12990_2713_1_525 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_485 e) ec12990_2713_1_94 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_485 e) ec12990_2713_1_160 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_485 e) (Nat.add ec12990_2713_1_94 ec12990_2713_1_160) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_2713_1_485 e) ec12990_2713_1_94 ec12990_2713_1_160

private theorem ec12990_2713_1_532 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_189 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2713_1_227 e).2.2.2.2.2.2.1 (ec12990_2713_1_504 e ec_h0)

private theorem ec12990_2713_1_548 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec12990_2713_1_374 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec12990_2713_1_244 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec12990_2713_1_374 e) (ec12990_2713_1_244 e) Bool.false (nat_lit 1) (nat_lit 3) (ec12990_2713_1_433 e)

private theorem ec12990_2713_1_551 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e) ec12990_2713_1_29 (ec12990_2713_1_290 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_387 e ec12990_2713_1_29 (ec12990_2713_1_76 e) (ec12990_2713_1_290 e) (ec12990_2713_1_383 e)

private theorem ec12990_2713_1_568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e) ec12990_2713_1_10 (ec12990_2713_1_292 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e) ec12990_2713_1_10 (ec12990_2713_1_244 e) (ec12990_2713_1_292 e) (ec12990_2713_1_436 e)

private theorem ec12990_2713_1_573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e) ec12990_2713_1_63 ec12990_2713_1_343 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_454 e ec12990_2713_1_63 (ec12990_2713_1_205 e) ec12990_2713_1_343 (ec12990_2713_1_453 e)

private theorem ec12990_2713_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e) ec12990_2713_1_8 ec12990_2713_1_103 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_387 e ec12990_2713_1_8 (ec12990_2713_1_205 e) ec12990_2713_1_103 (ec12990_2713_1_551 e)

private theorem ec12990_2713_1_579 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116) ec12990_2713_1_114 (ec12990_2713_1_574 e) ec12990_2713_1_114 (ec12990_2713_1_574 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 116) ec12990_2713_1_114 (ec12990_2713_1_574 e)

private theorem ec12990_2713_1_580 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116) ec12990_2713_1_114 (ec12990_2713_1_574 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116) ec12990_2713_1_114 (ec12990_2713_1_574 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 116) ec12990_2713_1_114 (ec12990_2713_1_574 e)

private theorem ec12990_2713_1_581 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116) ec12990_2713_1_114 (ec12990_2713_1_574 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116) ec12990_2713_1_114 (ec12990_2713_1_574 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_114 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 116) ec12990_2713_1_114 (ec12990_2713_1_574 e)

private theorem ec12990_2713_1_582 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116) ec12990_2713_1_114 (ec12990_2713_1_574 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116) ec12990_2713_1_114 (ec12990_2713_1_574 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_114 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 116) ec12990_2713_1_114 (ec12990_2713_1_574 e)

private theorem ec12990_2713_1_583 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_578 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_578 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_578 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_2713_1_578 e)

private theorem ec12990_2713_1_584 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_578 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_578 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_2713_1_578 e)

private theorem ec12990_2713_1_585 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_578 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_578 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_2713_1_578 e)

private theorem ec12990_2713_1_586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_578 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_578 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_578 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_2713_1_578 e)

private theorem ec12990_2713_1_592 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_374 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_244 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 4))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec12990_2713_1_374 e) (ec12990_2713_1_244 e) Bool.false (nat_lit 1) (nat_lit 4) (ec12990_2713_1_433 e) ((by decide +kernel))).1 (ec12990_2713_1_504 e ec_h0)

private theorem ec12990_2713_1_595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_2713_1_30 (ec12990_2713_1_474 e) ec12990_2713_1_16 (ec12990_2713_1_272 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec12990_2713_1_30 (ec12990_2713_1_474 e) ec12990_2713_1_16 (ec12990_2713_1_374 e) (ec12990_2713_1_272 e) (ec12990_2713_1_484 e)

private theorem ec12990_2713_1_596 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec12990_2713_1_30 (ec12990_2713_1_474 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_2713_1_374 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_30 ec12990_2713_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_487 e ec12990_2713_1_16 (ec12990_2713_1_374 e) (ec12990_2713_1_272 e) (ec12990_2713_1_484 e)

private theorem ec12990_2713_1_610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7231123676894144234659600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7231123676894144234659600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_180 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e)

private theorem ec12990_2713_1_611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7231123676894144234659600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7231123676894144234659600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e)

private theorem ec12990_2713_1_612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7231123676894144234659600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7231123676894144234659600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_180 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e)

private theorem ec12990_2713_1_613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_180 (ec12990_2713_1_607 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e)

private theorem ec12990_2713_1_614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_2713_1_609 e)

private theorem ec12990_2713_1_615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_2713_1_609 e)

private theorem ec12990_2713_1_616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_2713_1_609 e)

private theorem ec12990_2713_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_2713_1_609 e)

private theorem ec12990_2713_1_618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_2713_1_609 e)

private theorem ec12990_2713_1_619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_2713_1_609 e)

private theorem ec12990_2713_1_620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_2713_1_609 e)

private theorem ec12990_2713_1_621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec12990_2713_1_609 e)

private theorem ec12990_2713_1_622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec12990_2713_1_609 e)

private theorem ec12990_2713_1_624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e) ec12990_2713_1_37 ec12990_2713_1_193 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_454 e ec12990_2713_1_37 ec12990_2713_1_170 ec12990_2713_1_193 (ec12990_2713_1_573 e)

private theorem ec12990_2713_1_629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec12990_2713_1_30 (ec12990_2713_1_474 e)) (ec12990_2713_1_244 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_30 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_486 e (nat_lit 1) (ec12990_2713_1_244 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec12990_2713_1_595 e)

private theorem ec12990_2713_1_634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e) ec12990_2713_1_19 ec12990_2713_1_110 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_454 e ec12990_2713_1_19 ec12990_2713_1_69 ec12990_2713_1_110 (ec12990_2713_1_624 e)

private theorem ec12990_2713_1_640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e)) ec12990_2713_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_84 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_449 e (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec12990_2713_1_634 e)

private theorem ec12990_2713_1_648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7304910653188982441134000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7304910653188982441134000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_238 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)

private theorem ec12990_2713_1_649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) ec12990_2713_1_238 (ec12990_2713_1_642 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)

private theorem ec12990_2713_1_650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7304910653188982441134000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7304910653188982441134000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)

private theorem ec12990_2713_1_651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7304910653188982441134000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7304910653188982441134000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7304910653188982441134000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_238 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)

private theorem ec12990_2713_1_652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_2713_1_647 e)

private theorem ec12990_2713_1_653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec12990_2713_1_647 e)

private theorem ec12990_2713_1_654 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_2713_1_647 e)

private theorem ec12990_2713_1_655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_2713_1_647 e)

private theorem ec12990_2713_1_656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_2713_1_647 e)

private theorem ec12990_2713_1_657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_2713_1_647 e)

private theorem ec12990_2713_1_658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_2713_1_647 e)

private theorem ec12990_2713_1_659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec12990_2713_1_647 e)

private theorem ec12990_2713_1_660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec12990_2713_1_647 e)

private theorem ec12990_2713_1_661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_2713_1_647 e)

private theorem ec12990_2713_1_665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116) ec12990_2713_1_114 (ec12990_2713_1_574 e) ec12990_2713_1_82 (ec12990_2713_1_555 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_580 e ec12990_2713_1_82 (ec12990_2713_1_417 e) (ec12990_2713_1_555 e) (ec12990_2713_1_579 e)

private theorem ec12990_2713_1_666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116) ec12990_2713_1_114 (ec12990_2713_1_574 e)) (ec12990_2713_1_417 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_114 ec12990_2713_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_582 e ec12990_2713_1_82 (ec12990_2713_1_417 e) (ec12990_2713_1_555 e) (ec12990_2713_1_579 e)

private theorem ec12990_2713_1_669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) ec12990_2713_1_274 (ec12990_2713_1_668 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)

private theorem ec12990_2713_1_670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_274 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)

private theorem ec12990_2713_1_671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_274 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)

private theorem ec12990_2713_1_673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669961428175700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669961428175700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669961428175700) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)

private theorem ec12990_2713_1_674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_2713_1_672 e)

private theorem ec12990_2713_1_675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec12990_2713_1_672 e)

private theorem ec12990_2713_1_676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec12990_2713_1_672 e)

private theorem ec12990_2713_1_677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_2713_1_672 e)

private theorem ec12990_2713_1_678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_2713_1_672 e)

private theorem ec12990_2713_1_679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_2713_1_672 e)

private theorem ec12990_2713_1_680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_2713_1_672 e)

private theorem ec12990_2713_1_681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_2713_1_672 e)

private theorem ec12990_2713_1_682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_2713_1_672 e)

private theorem ec12990_2713_1_683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec12990_2713_1_672 e)

private theorem ec12990_2713_1_684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_2713_1_672 e)

private theorem ec12990_2713_1_686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) ec12990_2713_1_45 ec12990_2713_1_285 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec12990_2713_1_45) (Nat.mul n ec12990_2713_1_285) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_680 e ec12990_2713_1_45 ec12990_2713_1_285

private theorem ec12990_2713_1_688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_174 (ec12990_2713_1_599 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_611 e ec12990_2713_1_174 (ec12990_2713_1_251 e) (ec12990_2713_1_599 e) (ec12990_2713_1_613 e)

private theorem ec12990_2713_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116) ec12990_2713_1_114 (ec12990_2713_1_574 e) ec12990_2713_1_62 (ec12990_2713_1_500 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_580 e ec12990_2713_1_62 (ec12990_2713_1_374 e) (ec12990_2713_1_500 e) (ec12990_2713_1_665 e)

private theorem ec12990_2713_1_690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_485 e) (Nat.add ec12990_2713_1_64 ec12990_2713_1_115) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_2713_1_485 e) (ec12990_2713_1_244 e) (ec12990_2713_1_381 e) ec12990_2713_1_64 ec12990_2713_1_115 (ec12990_2713_1_487 e (nat_lit 1) (ec12990_2713_1_244 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec12990_2713_1_595 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_2713_1_485 e) (ec12990_2713_1_374 e) ec12990_2713_1_81 (nat_lit 4) (ec12990_2713_1_486 e ec12990_2713_1_16 (ec12990_2713_1_374 e) (ec12990_2713_1_272 e) (ec12990_2713_1_484 e))) (ec12990_2713_1_548 e)

private theorem ec12990_2713_1_692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116) ec12990_2713_1_114 (ec12990_2713_1_574 e) ec12990_2713_1_32 (ec12990_2713_1_425 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_580 e ec12990_2713_1_32 (ec12990_2713_1_244 e) (ec12990_2713_1_425 e) (ec12990_2713_1_689 e)

private theorem ec12990_2713_1_693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e)) (ec12990_2713_1_67 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_180 ec12990_2713_1_162) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_612 e ec12990_2713_1_162 (ec12990_2713_1_67 e) (ec12990_2713_1_589 e) (ec12990_2713_1_688 e)

private theorem ec12990_2713_1_694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_162 (ec12990_2713_1_589 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_611 e ec12990_2713_1_162 (ec12990_2713_1_67 e) (ec12990_2713_1_589 e) (ec12990_2713_1_688 e)

private theorem ec12990_2713_1_695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116) ec12990_2713_1_114 (ec12990_2713_1_574 e) ec12990_2713_1_13 (ec12990_2713_1_293 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_580 e ec12990_2713_1_13 (ec12990_2713_1_246 e) (ec12990_2713_1_293 e) (ec12990_2713_1_692 e)

private theorem ec12990_2713_1_696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) ec12990_2713_1_231 (ec12990_2713_1_639 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_650 e ec12990_2713_1_231 (ec12990_2713_1_251 e) (ec12990_2713_1_639 e) (ec12990_2713_1_649 e)

private theorem ec12990_2713_1_697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_151 (ec12990_2713_1_572 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_611 e ec12990_2713_1_151 (ec12990_2713_1_179 e) (ec12990_2713_1_572 e) (ec12990_2713_1_694 e)

private theorem ec12990_2713_1_698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) ec12990_2713_1_268 (ec12990_2713_1_667 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_673 e ec12990_2713_1_268 (ec12990_2713_1_251 e) (ec12990_2713_1_667 e) (ec12990_2713_1_669 e)

private theorem ec12990_2713_1_699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_140 (ec12990_2713_1_560 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_611 e ec12990_2713_1_140 (ec12990_2713_1_207 e) (ec12990_2713_1_560 e) (ec12990_2713_1_697 e)

private theorem ec12990_2713_1_700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) ec12990_2713_1_222 (ec12990_2713_1_637 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_650 e ec12990_2713_1_222 (ec12990_2713_1_67 e) (ec12990_2713_1_637 e) (ec12990_2713_1_696 e)

private theorem ec12990_2713_1_701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) (ec12990_2713_1_67 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_238 ec12990_2713_1_222) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_651 e ec12990_2713_1_222 (ec12990_2713_1_67 e) (ec12990_2713_1_637 e) (ec12990_2713_1_696 e)

private theorem ec12990_2713_1_702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_122 (ec12990_2713_1_549 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_611 e ec12990_2713_1_122 ec12990_2713_1_170 (ec12990_2713_1_549 e) (ec12990_2713_1_699 e)

private theorem ec12990_2713_1_703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_108 (ec12990_2713_1_540 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_611 e ec12990_2713_1_108 (ec12990_2713_1_43 e) (ec12990_2713_1_540 e) (ec12990_2713_1_702 e)

private theorem ec12990_2713_1_704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) ec12990_2713_1_211 (ec12990_2713_1_633 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_650 e ec12990_2713_1_211 (ec12990_2713_1_179 e) (ec12990_2713_1_633 e) (ec12990_2713_1_700 e)

private theorem ec12990_2713_1_705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) ec12990_2713_1_258 (ec12990_2713_1_664 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_673 e ec12990_2713_1_258 (ec12990_2713_1_67 e) (ec12990_2713_1_664 e) (ec12990_2713_1_698 e)

private theorem ec12990_2713_1_706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_88 (ec12990_2713_1_496 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_611 e ec12990_2713_1_88 (ec12990_2713_1_271 e) (ec12990_2713_1_496 e) (ec12990_2713_1_703 e)

private theorem ec12990_2713_1_707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_65 (ec12990_2713_1_428 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_611 e ec12990_2713_1_65 (ec12990_2713_1_201 e) (ec12990_2713_1_428 e) (ec12990_2713_1_706 e)

private theorem ec12990_2713_1_708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) ec12990_2713_1_204 (ec12990_2713_1_630 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_650 e ec12990_2713_1_204 (ec12990_2713_1_207 e) (ec12990_2713_1_630 e) (ec12990_2713_1_704 e)

private theorem ec12990_2713_1_709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_44 (ec12990_2713_1_294 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_611 e ec12990_2713_1_44 (ec12990_2713_1_254 e) (ec12990_2713_1_294 e) (ec12990_2713_1_707 e)

private theorem ec12990_2713_1_710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) ec12990_2713_1_240 (ec12990_2713_1_662 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_673 e ec12990_2713_1_240 (ec12990_2713_1_244 e) (ec12990_2713_1_662 e) (ec12990_2713_1_705 e)

private theorem ec12990_2713_1_711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e)) ec12990_2713_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_180 ec12990_2713_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_612 e ec12990_2713_1_2 ec12990_2713_1_45 (ec12990_2713_1_226 e) (ec12990_2713_1_709 e)

private theorem ec12990_2713_1_712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_2 (ec12990_2713_1_226 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_611 e ec12990_2713_1_2 ec12990_2713_1_45 (ec12990_2713_1_226 e) (ec12990_2713_1_709 e)

private theorem ec12990_2713_1_713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) ec12990_2713_1_184 (ec12990_2713_1_625 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_650 e ec12990_2713_1_184 (ec12990_2713_1_199 e) (ec12990_2713_1_625 e) (ec12990_2713_1_708 e)

private theorem ec12990_2713_1_714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) ec12990_2713_1_171 (ec12990_2713_1_605 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_650 e ec12990_2713_1_171 (ec12990_2713_1_256 e) (ec12990_2713_1_605 e) (ec12990_2713_1_713 e)

private theorem ec12990_2713_1_715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) ec12990_2713_1_232 (ec12990_2713_1_646 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_673 e ec12990_2713_1_232 (ec12990_2713_1_179 e) (ec12990_2713_1_646 e) (ec12990_2713_1_710 e)

private theorem ec12990_2713_1_716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) ec12990_2713_1_159 (ec12990_2713_1_601 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_650 e ec12990_2713_1_159 (ec12990_2713_1_43 e) (ec12990_2713_1_601 e) (ec12990_2713_1_714 e)

private theorem ec12990_2713_1_717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_2713_1_203 e) (ec12990_2713_1_98 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_322 ec12990_2713_1_202) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_620 e (ec12990_2713_1_98 e) (ec12990_2713_1_203 e) ec12990_2713_1_322 ec12990_2713_1_202 (ec12990_2713_1_615 e (ec12990_2713_1_67 e) ec12990_2713_1_298 (nat_lit 1000) (ec12990_2713_1_610 e ec12990_2713_1_162 (ec12990_2713_1_67 e) (ec12990_2713_1_589 e) (ec12990_2713_1_688 e))) (ec12990_2713_1_612 e (nat_lit 1) (ec12990_2713_1_203 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7231123676894144234659600)) (ec12990_2713_1_712 e))

private theorem ec12990_2713_1_718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_322 ec12990_2713_1_202) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_717 e (ec12990_2713_1_155 e)

private theorem ec12990_2713_1_719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_2713_1_207 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_274 ec12990_2713_1_219) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_671 e ec12990_2713_1_219 (ec12990_2713_1_207 e) (ec12990_2713_1_641 e) (ec12990_2713_1_715 e)

private theorem ec12990_2713_1_720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) ec12990_2713_1_219 (ec12990_2713_1_641 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_673 e ec12990_2713_1_219 (ec12990_2713_1_207 e) (ec12990_2713_1_641 e) (ec12990_2713_1_715 e)

private theorem ec12990_2713_1_721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (ec12990_2713_1_207 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_274 ec12990_2713_1_219) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_670 e ec12990_2713_1_219 (ec12990_2713_1_207 e) (ec12990_2713_1_641 e) (ec12990_2713_1_715 e)

private theorem ec12990_2713_1_722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_271 e) ec12990_2713_1_190) (Nat.add ec12990_2713_1_239 ec12990_2713_1_275) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_622 e (ec12990_2713_1_271 e) ec12990_2713_1_190 ec12990_2713_1_239 ec12990_2713_1_275 (ec12990_2713_1_612 e ec12990_2713_1_88 (ec12990_2713_1_271 e) (ec12990_2713_1_496 e) (ec12990_2713_1_703 e)) (ec12990_2713_1_618 e ec12990_2713_1_170 ec12990_2713_1_263 (nat_lit 3) (ec12990_2713_1_612 e ec12990_2713_1_122 ec12990_2713_1_170 (ec12990_2713_1_549 e) (ec12990_2713_1_699 e)))

private theorem ec12990_2713_1_723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec12990_2713_1_75 (ec12990_2713_1_179 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_224 ec12990_2713_1_287) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_619 e ec12990_2713_1_75 (ec12990_2713_1_179 e) ec12990_2713_1_224 ec12990_2713_1_287 (ec12990_2713_1_615 e ec12990_2713_1_45 ec12990_2713_1_210 (nat_lit 18446744073709551616) (ec12990_2713_1_610 e ec12990_2713_1_2 ec12990_2713_1_45 (ec12990_2713_1_226 e) (ec12990_2713_1_709 e))) (ec12990_2713_1_612 e ec12990_2713_1_151 (ec12990_2713_1_179 e) (ec12990_2713_1_572 e) (ec12990_2713_1_694 e))

private theorem ec12990_2713_1_724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_2713_1_207 e) (ec12990_2713_1_67 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_364 ec12990_2713_1_380) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_654 e (ec12990_2713_1_207 e) (ec12990_2713_1_67 e) ec12990_2713_1_364 ec12990_2713_1_380 (ec12990_2713_1_648 e ec12990_2713_1_204 (ec12990_2713_1_207 e) (ec12990_2713_1_630 e) (ec12990_2713_1_704 e)) (ec12990_2713_1_701 e)

private theorem ec12990_2713_1_725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_364 ec12990_2713_1_380) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_724 e (ec12990_2713_1_366 e ec_h0)

private theorem ec12990_2713_1_726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) ec12990_2713_1_154 (ec12990_2713_1_593 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_650 e ec12990_2713_1_154 ec12990_2713_1_24 (ec12990_2713_1_593 e) (ec12990_2713_1_716 e)

private theorem ec12990_2713_1_727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) ec12990_2713_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_238 ec12990_2713_1_154) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_651 e ec12990_2713_1_154 ec12990_2713_1_24 (ec12990_2713_1_593 e) (ec12990_2713_1_716 e)

private theorem ec12990_2713_1_728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_2713_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_238 ec12990_2713_1_154) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_648 e ec12990_2713_1_154 ec12990_2713_1_24 (ec12990_2713_1_593 e) (ec12990_2713_1_716 e)

private theorem ec12990_2713_1_729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.mul (Nat.succ (nat_lit 99)) ec12990_2713_1_403) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_614 e ec12990_2713_1_403 Bool.false (nat_lit 99) (ec12990_2713_1_718 e)

private theorem ec12990_2713_1_730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_201 e) (ec12990_2713_1_43 e)) (Nat.add ec12990_2713_1_228 ec12990_2713_1_253) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_622 e (ec12990_2713_1_201 e) (ec12990_2713_1_43 e) ec12990_2713_1_228 ec12990_2713_1_253 (ec12990_2713_1_612 e ec12990_2713_1_65 (ec12990_2713_1_201 e) (ec12990_2713_1_428 e) (ec12990_2713_1_706 e)) (ec12990_2713_1_612 e ec12990_2713_1_108 (ec12990_2713_1_43 e) (ec12990_2713_1_540 e) (ec12990_2713_1_702 e))

private theorem ec12990_2713_1_731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec12990_2713_1_235 (ec12990_2713_1_205 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e) (Nat.add ec12990_2713_1_344 ec12990_2713_1_336) ec12990_2713_1_235 (ec12990_2713_1_205 e) (Nat.add ec12990_2713_1_125 ec12990_2713_1_149) (ec12990_2713_1_99 ec12990_2713_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec12990_2713_1_455 e) ec12990_2713_1_69 ec12990_2713_1_185 ec12990_2713_1_125 ec12990_2713_1_149 (ec12990_2713_1_449 e ec12990_2713_1_19 ec12990_2713_1_69 ec12990_2713_1_110 (ec12990_2713_1_624 e)) (ec12990_2713_1_461 e ec12990_2713_1_170 ec12990_2713_1_137 (nat_lit 64) (ec12990_2713_1_449 e ec12990_2713_1_37 ec12990_2713_1_170 ec12990_2713_1_193 (ec12990_2713_1_573 e)))) (ec12990_2713_1_450 e ec12990_2713_1_63 (ec12990_2713_1_205 e) ec12990_2713_1_343 (ec12990_2713_1_453 e)) (nat_lit 9) ((by decide +kernel)) (ec12990_2713_1_456 e ec12990_2713_1_344 ec12990_2713_1_336 Bool.true Bool.true (ec12990_2713_1_456 e ec12990_2713_1_156 ec12990_2713_1_250 Bool.false Bool.true (ec12990_2713_1_462 e ec12990_2713_1_134 Bool.false (nat_lit 9) (ec12990_2713_1_464 e ec12990_2713_1_69 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2713_1_119 (nat_lit 0) (ec12990_2713_1_450 e ec12990_2713_1_19 ec12990_2713_1_69 ec12990_2713_1_110 (ec12990_2713_1_624 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec12990_2713_1_455 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec12990_2713_1_69 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec12990_2713_1_462 e ec12990_2713_1_230 Bool.true (nat_lit 63) (ec12990_2713_1_457 e ec12990_2713_1_182 ec12990_2713_1_77 ec12990_2713_1_152 ec12990_2713_1_124 (ec12990_2713_1_460 e ec12990_2713_1_170 ec12990_2713_1_131 (nat_lit 10) (ec12990_2713_1_450 e ec12990_2713_1_37 ec12990_2713_1_170 ec12990_2713_1_193 (ec12990_2713_1_573 e))) (ec12990_2713_1_461 e ec12990_2713_1_45 ec12990_2713_1_112 (nat_lit 7) (ec12990_2713_1_640 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266 (Nat.add ec12990_2713_1_100 ec12990_2713_1_87) ec12990_2713_1_182 ec12990_2713_1_77 (Nat.mul (nat_lit 10) ec12990_2713_1_90) (Nat.mul (nat_lit 7) ec12990_2713_1_61) (ec12990_2713_1_324 ec12990_2713_1_170 ec12990_2713_1_90 (nat_lit 10) (ec12990_2713_1_311 ec12990_2713_1_18 ec12990_2713_1_170 ec12990_2713_1_113 ec12990_2713_1_310)) (ec12990_2713_1_323 ec12990_2713_1_45 ec12990_2713_1_61 (nat_lit 7) (ec12990_2713_1_309 (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec12990_2713_1_506)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec12990_2713_1_312 ec12990_2713_1_181 ec12990_2713_1_68 ec12990_2713_1_100 ec12990_2713_1_87 (ec12990_2713_1_323 ec12990_2713_1_170 ec12990_2713_1_95 (nat_lit 100) (ec12990_2713_1_309 ec12990_2713_1_18 ec12990_2713_1_170 ec12990_2713_1_113 ec12990_2713_1_310)) (ec12990_2713_1_324 ec12990_2713_1_45 ec12990_2713_1_57 (nat_lit 70) (ec12990_2713_1_311 (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec12990_2713_1_506)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec12990_2713_1_456 e ec12990_2713_1_249 ec12990_2713_1_142 Bool.false Bool.true (ec12990_2713_1_462 e ec12990_2713_1_234 Bool.false (nat_lit 9) (ec12990_2713_1_464 e ec12990_2713_1_74 (ec12990_2713_1_205 e) ec12990_2713_1_130 ec12990_2713_1_147 (ec12990_2713_1_460 e ec12990_2713_1_45 ec12990_2713_1_102 (nat_lit 100000) (ec12990_2713_1_450 e (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec12990_2713_1_634 e))) (ec12990_2713_1_449 e ec12990_2713_1_63 (ec12990_2713_1_205 e) ec12990_2713_1_343 (ec12990_2713_1_453 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e) (Nat.add ec12990_2713_1_215 ec12990_2713_1_208) ec12990_2713_1_74 (ec12990_2713_1_205 e) (Nat.mul (nat_lit 100000) ec12990_2713_1_91) (ec12990_2713_1_71 ec12990_2713_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_2713_1_391 e) ec12990_2713_1_45 ec12990_2713_1_91 (nat_lit 100000) (ec12990_2713_1_392 e (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec12990_2713_1_577 e))) (ec12990_2713_1_394 e ec12990_2713_1_8 (ec12990_2713_1_205 e) ec12990_2713_1_103 (ec12990_2713_1_551 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_2713_1_391 e) ec12990_2713_1_215 ec12990_2713_1_208 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_2713_1_391 e) ec12990_2713_1_198 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_2713_1_391 e) ec12990_2713_1_73 (ec12990_2713_1_76 e) ec12990_2713_1_109 ec12990_2713_1_121 (ec12990_2713_1_395 e ec12990_2713_1_45 ec12990_2713_1_89 (nat_lit 100) (ec12990_2713_1_394 e (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec12990_2713_1_577 e))) (ec12990_2713_1_392 e ec12990_2713_1_29 (ec12990_2713_1_76 e) (ec12990_2713_1_290 e) (ec12990_2713_1_383 e)) (ec12990_2713_1_83 ec12990_2713_1_178 (ec12990_2713_1_76 e) (ec12990_2713_1_83 ec12990_2713_1_158 ec12990_2713_1_178 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec12990_2713_1_158 ec12990_2713_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec12990_2713_1_158 ec12990_2713_1_45 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec12990_2713_1_178 ec12990_2713_1_158 ec12990_2713_1_168.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec12990_2713_1_167 (ec12990_2713_1_52 e) (ec12990_2713_1_22 e ec_h0) ec12990_2713_1_169)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_2713_1_391 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_2713_1_76 e)) (ec12990_2713_1_205 e) ec12990_2713_1_136 ec12990_2713_1_105 (ec12990_2713_1_395 e (ec12990_2713_1_76 e) ec12990_2713_1_123 (nat_lit 1000) (ec12990_2713_1_394 e ec12990_2713_1_29 (ec12990_2713_1_76 e) (ec12990_2713_1_290 e) (ec12990_2713_1_383 e))) (ec12990_2713_1_392 e ec12990_2713_1_8 (ec12990_2713_1_205 e) ec12990_2713_1_103 (ec12990_2713_1_551 e)) (ec12990_2713_1_143 e).2.1))))) (ec12990_2713_1_462 e ec12990_2713_1_126 Bool.true (nat_lit 999551) (ec12990_2713_1_457 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2713_1_45 (nat_lit 0) ec12990_2713_1_112 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_2713_1_455 e)) (ec12990_2713_1_640 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec12990_2713_1_732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) ec12990_2713_1_552 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_414 ec12990_2713_1_552) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_617 e ec12990_2713_1_414 ec12990_2713_1_552 Bool.false Bool.false (ec12990_2713_1_729 e)

private theorem ec12990_2713_1_733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_2713_1_179 e) ec12990_2713_1_75 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_2713_1_179 e) ec12990_2713_1_75) (ec12990_2713_1_205 e) ec12990_2713_1_235 (ec12990_2713_1_34 (nat_lit 64) (ec12990_2713_1_179 e) ec12990_2713_1_45 ((ec12990_2713_1_143 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2713_1_167 (ec12990_2713_1_52 e) ec12990_2713_1_169 (ec12990_2713_1_22 e ec_h0)))) (ec12990_2713_1_731 e ec_h0)

private theorem ec12990_2713_1_734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (ec12990_2713_1_67 e) ec12990_2713_1_416 → @LE.le Real Real.instLE (ec12990_2713_1_207 e) (ec12990_2713_1_67 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_401 ec12990_2713_1_416) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_674 e (ec12990_2713_1_207 e) (ec12990_2713_1_67 e) ec12990_2713_1_401 ec12990_2713_1_416 (ec12990_2713_1_719 e)

private theorem ec12990_2713_1_735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.mul (Nat.succ (nat_lit 98999)) ec12990_2713_1_505) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_657 e ec12990_2713_1_505 Bool.false (nat_lit 98999) (ec12990_2713_1_725 e ec_h0)

private theorem ec12990_2713_1_736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec12990_2713_1_75 (ec12990_2713_1_179 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec12990_2713_1_179 e) ec12990_2713_1_75 (ec12990_2713_1_733 e ec_h0)

private theorem ec12990_2713_1_737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_2713_1_24) (Nat.mul (nat_lit 2) ec12990_2713_1_337) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_655 e ec12990_2713_1_24 ec12990_2713_1_337 (nat_lit 2) (ec12990_2713_1_727 e)

private theorem ec12990_2713_1_738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) ec12990_2713_1_170 ec12990_2713_1_305 → @Eq Real ec12990_2713_1_24 ec12990_2713_1_170 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_342 ec12990_2713_1_305) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_660 e ec12990_2713_1_24 ec12990_2713_1_170 ec12990_2713_1_342 ec12990_2713_1_305 (ec12990_2713_1_728 e)

private theorem ec12990_2713_1_739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_2713_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_238 ec12990_2713_1_138) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_648 e ec12990_2713_1_138 ec12990_2713_1_28 (ec12990_2713_1_587 e) (ec12990_2713_1_726 e)

private theorem ec12990_2713_1_740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) ec12990_2713_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_238 ec12990_2713_1_138) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_651 e ec12990_2713_1_138 ec12990_2713_1_28 (ec12990_2713_1_587 e) (ec12990_2713_1_726 e)

private theorem ec12990_2713_1_741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) ec12990_2713_1_138 (ec12990_2713_1_587 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_650 e ec12990_2713_1_138 ec12990_2713_1_28 (ec12990_2713_1_587 e) (ec12990_2713_1_726 e)

private theorem ec12990_2713_1_742 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_2713_1_207 e) (ec12990_2713_1_179 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_369 ec12990_2713_1_362) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_652 e (ec12990_2713_1_179 e) (ec12990_2713_1_207 e) ec12990_2713_1_369 ec12990_2713_1_362 (ec12990_2713_1_648 e ec12990_2713_1_211 (ec12990_2713_1_179 e) (ec12990_2713_1_633 e) (ec12990_2713_1_700 e)) (ec12990_2713_1_651 e ec12990_2713_1_204 (ec12990_2713_1_207 e) (ec12990_2713_1_630 e) (ec12990_2713_1_704 e))

private theorem ec12990_2713_1_743 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_369 ec12990_2713_1_362) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_742 e (ec12990_2713_1_196 e)

private theorem ec12990_2713_1_744 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (ec12990_2713_1_43 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_274 ec12990_2713_1_212) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_670 e ec12990_2713_1_212 (ec12990_2713_1_43 e) (ec12990_2713_1_638 e) (ec12990_2713_1_720 e)

private theorem ec12990_2713_1_745 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) ec12990_2713_1_212 (ec12990_2713_1_638 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_673 e ec12990_2713_1_212 (ec12990_2713_1_43 e) (ec12990_2713_1_638 e) (ec12990_2713_1_720 e)

private theorem ec12990_2713_1_746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_2713_1_43 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_274 ec12990_2713_1_212) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_671 e ec12990_2713_1_212 (ec12990_2713_1_43 e) (ec12990_2713_1_638 e) (ec12990_2713_1_720 e)

private theorem ec12990_2713_1_747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_2713_1_271 e) (ec12990_2713_1_254 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_242 ec12990_2713_1_217) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_616 e (ec12990_2713_1_271 e) (ec12990_2713_1_254 e) ec12990_2713_1_242 ec12990_2713_1_217 (ec12990_2713_1_610 e ec12990_2713_1_88 (ec12990_2713_1_271 e) (ec12990_2713_1_496 e) (ec12990_2713_1_703 e)) (ec12990_2713_1_612 e ec12990_2713_1_44 (ec12990_2713_1_254 e) (ec12990_2713_1_294 e) (ec12990_2713_1_707 e))

private theorem ec12990_2713_1_748 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_2713_1_251 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_271 e) ec12990_2713_1_190) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_321 ec12990_2713_1_411) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_616 e (ec12990_2713_1_251 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_271 e) ec12990_2713_1_190) ec12990_2713_1_321 ec12990_2713_1_411 (ec12990_2713_1_610 e ec12990_2713_1_174 (ec12990_2713_1_251 e) (ec12990_2713_1_599 e) (ec12990_2713_1_613 e)) (ec12990_2713_1_722 e)

private theorem ec12990_2713_1_749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec12990_2713_1_181 ec12990_2713_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_279 ec12990_2713_1_223) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_619 e ec12990_2713_1_181 ec12990_2713_1_68 ec12990_2713_1_279 ec12990_2713_1_223 (ec12990_2713_1_615 e ec12990_2713_1_170 ec12990_2713_1_265 (nat_lit 100) (ec12990_2713_1_610 e ec12990_2713_1_122 ec12990_2713_1_170 (ec12990_2713_1_549 e) (ec12990_2713_1_699 e))) (ec12990_2713_1_618 e ec12990_2713_1_45 ec12990_2713_1_209 (nat_lit 70) (ec12990_2713_1_711 e))

private theorem ec12990_2713_1_750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_279 ec12990_2713_1_223) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_749 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec12990_2713_1_751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_203 e) (ec12990_2713_1_43 e))) (Nat.add ec12990_2713_1_200 ec12990_2713_1_252) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec12990_2713_1_609 e) (ec12990_2713_1_203 e) (ec12990_2713_1_43 e) ec12990_2713_1_200 ec12990_2713_1_252 (ec12990_2713_1_610 e (nat_lit 1) (ec12990_2713_1_203 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7231123676894144234659600)) (ec12990_2713_1_712 e)) (ec12990_2713_1_610 e ec12990_2713_1_108 (ec12990_2713_1_43 e) (ec12990_2713_1_540 e) (ec12990_2713_1_702 e))

private theorem ec12990_2713_1_752 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_2713_1_28)) ec12990_2713_1_331 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec12990_2713_1_647 e) ec12990_2713_1_28 ec12990_2713_1_331 (ec12990_2713_1_740 e)

private theorem ec12990_2713_1_753 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_2713_1_199 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_2713_1_67 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_361 ec12990_2713_1_385) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_660 e (ec12990_2713_1_199 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_2713_1_67 e)) ec12990_2713_1_361 ec12990_2713_1_385 (ec12990_2713_1_648 e ec12990_2713_1_184 (ec12990_2713_1_199 e) (ec12990_2713_1_625 e) (ec12990_2713_1_708 e)) (ec12990_2713_1_655 e (ec12990_2713_1_67 e) ec12990_2713_1_380 (nat_lit 10) (ec12990_2713_1_701 e))

private theorem ec12990_2713_1_754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_361 ec12990_2713_1_385) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_753 e (ec12990_2713_1_145 e).2.1

private theorem ec12990_2713_1_755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) ec12990_2713_1_54 ec12990_2713_1_347 → @Eq Real ec12990_2713_1_28 ec12990_2713_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_332 ec12990_2713_1_347) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_660 e ec12990_2713_1_28 ec12990_2713_1_54 ec12990_2713_1_332 ec12990_2713_1_347 (ec12990_2713_1_739 e)

private theorem ec12990_2713_1_756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.mul (Nat.succ (nat_lit 98999)) ec12990_2713_1_502) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_657 e ec12990_2713_1_502 Bool.false (nat_lit 98999) (ec12990_2713_1_743 e)

private theorem ec12990_2713_1_757 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.mul (Nat.succ (nat_lit 2)) ec12990_2713_1_402) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_614 e ec12990_2713_1_402 Bool.true (nat_lit 2) (ec12990_2713_1_750 e)

private theorem ec12990_2713_1_758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_2713_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_238 ec12990_2713_1_128) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_648 e ec12990_2713_1_128 ec12990_2713_1_25 (ec12990_2713_1_575 e) (ec12990_2713_1_741 e)

private theorem ec12990_2713_1_759 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) ec12990_2713_1_128 (ec12990_2713_1_575 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_650 e ec12990_2713_1_128 ec12990_2713_1_25 (ec12990_2713_1_575 e) (ec12990_2713_1_741 e)

private theorem ec12990_2713_1_760 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) ec12990_2713_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_238 ec12990_2713_1_128) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_651 e ec12990_2713_1_128 ec12990_2713_1_25 (ec12990_2713_1_575 e) (ec12990_2713_1_741 e)

private theorem ec12990_2713_1_761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (ec12990_2713_1_251 e) ec12990_2713_1_314 → @Eq Real (ec12990_2713_1_251 e) (ec12990_2713_1_229 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_368 ec12990_2713_1_314) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_620 e (ec12990_2713_1_229 e) (ec12990_2713_1_251 e) ec12990_2713_1_368 ec12990_2713_1_314 (ec12990_2713_1_751 e)

private theorem ec12990_2713_1_762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) ec12990_2713_1_25 ec12990_2713_1_329 → @Eq Real ec12990_2713_1_25 ec12990_2713_1_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_331 ec12990_2713_1_329) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_652 e ec12990_2713_1_31 ec12990_2713_1_25 ec12990_2713_1_331 ec12990_2713_1_329 (ec12990_2713_1_752 e)

private theorem ec12990_2713_1_763 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) ec12990_2713_1_539 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_409 ec12990_2713_1_539) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_617 e ec12990_2713_1_409 ec12990_2713_1_539 Bool.true Bool.false (ec12990_2713_1_757 e)

private theorem ec12990_2713_1_764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.mul (Nat.succ (nat_lit 99)) ec12990_2713_1_507) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_657 e ec12990_2713_1_507 Bool.false (nat_lit 99) (ec12990_2713_1_754 e)

private theorem ec12990_2713_1_765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (ec12990_2713_1_417 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_274 ec12990_2713_1_206) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_670 e ec12990_2713_1_206 (ec12990_2713_1_417 e) (ec12990_2713_1_632 e) (ec12990_2713_1_745 e)

private theorem ec12990_2713_1_766 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) ec12990_2713_1_206 (ec12990_2713_1_632 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_673 e ec12990_2713_1_206 (ec12990_2713_1_417 e) (ec12990_2713_1_632 e) (ec12990_2713_1_745 e)

private theorem ec12990_2713_1_767 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_2713_1_417 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_274 ec12990_2713_1_206) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_671 e ec12990_2713_1_206 (ec12990_2713_1_417 e) (ec12990_2713_1_632 e) (ec12990_2713_1_745 e)

private theorem ec12990_2713_1_768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_2713_1_423 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_238 ec12990_2713_1_111) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_648 e ec12990_2713_1_111 (ec12990_2713_1_423 e) (ec12990_2713_1_553 e) (ec12990_2713_1_759 e)

private theorem ec12990_2713_1_769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) ec12990_2713_1_111 (ec12990_2713_1_553 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_650 e ec12990_2713_1_111 (ec12990_2713_1_423 e) (ec12990_2713_1_553 e) (ec12990_2713_1_759 e)

private theorem ec12990_2713_1_770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) (ec12990_2713_1_423 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_238 ec12990_2713_1_111) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_651 e ec12990_2713_1_111 (ec12990_2713_1_423 e) (ec12990_2713_1_553 e) (ec12990_2713_1_759 e)

private theorem ec12990_2713_1_771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_2713_1_251 e) (ec12990_2713_1_229 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_368 ec12990_2713_1_314) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_761 e (ec12990_2713_1_612 e ec12990_2713_1_174 (ec12990_2713_1_251 e) (ec12990_2713_1_599 e) (ec12990_2713_1_613 e))

private theorem ec12990_2713_1_772 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_368 ec12990_2713_1_314) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_771 e (ec12990_2713_1_532 e ec_h0)

private theorem ec12990_2713_1_773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) ec12990_2713_1_475 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_513 ec12990_2713_1_475) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_658 e ec12990_2713_1_513 ec12990_2713_1_475 Bool.false Bool.false (ec12990_2713_1_764 e)

private theorem ec12990_2713_1_774 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_2713_1_170) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_238 ec12990_2713_1_86) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_648 e ec12990_2713_1_86 ec12990_2713_1_170 (ec12990_2713_1_534 e) (ec12990_2713_1_769 e)

private theorem ec12990_2713_1_775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) ec12990_2713_1_86 (ec12990_2713_1_534 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_650 e ec12990_2713_1_86 ec12990_2713_1_170 (ec12990_2713_1_534 e) (ec12990_2713_1_769 e)

private theorem ec12990_2713_1_776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) ec12990_2713_1_170 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_238 ec12990_2713_1_86) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_651 e ec12990_2713_1_86 ec12990_2713_1_170 (ec12990_2713_1_534 e) (ec12990_2713_1_769 e)

private theorem ec12990_2713_1_777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) ec12990_2713_1_72 ec12990_2713_1_302 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_417 e) ec12990_2713_1_72) (Nat.add ec12990_2713_1_393 ec12990_2713_1_302) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_683 e (ec12990_2713_1_417 e) ec12990_2713_1_72 ec12990_2713_1_393 ec12990_2713_1_302 (ec12990_2713_1_765 e)

private theorem ec12990_2713_1_778 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_260 e) ec12990_2713_1_188) ec12990_2713_1_434 → @LE.le Real Real.instLE (ec12990_2713_1_423 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_260 e) ec12990_2713_1_188) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_318 ec12990_2713_1_434) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_654 e (ec12990_2713_1_423 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_260 e) ec12990_2713_1_188) ec12990_2713_1_318 ec12990_2713_1_434 (ec12990_2713_1_768 e)

private theorem ec12990_2713_1_779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (ec12990_2713_1_408 e) ec12990_2713_1_482 → @Eq Real (ec12990_2713_1_417 e) (ec12990_2713_1_408 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_386 ec12990_2713_1_482) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_675 e (ec12990_2713_1_417 e) (ec12990_2713_1_408 e) ec12990_2713_1_386 ec12990_2713_1_482 (ec12990_2713_1_767 e)

private theorem ec12990_2713_1_780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.mul (Nat.succ (nat_lit 99)) ec12990_2713_1_477) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_614 e ec12990_2713_1_477 Bool.false (nat_lit 99) (ec12990_2713_1_772 e ec_h0)

private theorem ec12990_2713_1_781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (ec12990_2713_1_374 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_274 ec12990_2713_1_186) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_670 e ec12990_2713_1_186 (ec12990_2713_1_374 e) (ec12990_2713_1_626 e) (ec12990_2713_1_766 e)

private theorem ec12990_2713_1_782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) ec12990_2713_1_186 (ec12990_2713_1_626 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_673 e ec12990_2713_1_186 (ec12990_2713_1_374 e) (ec12990_2713_1_626 e) (ec12990_2713_1_766 e)

private theorem ec12990_2713_1_783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_2713_1_374 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_274 ec12990_2713_1_186) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_671 e ec12990_2713_1_186 (ec12990_2713_1_374 e) (ec12990_2713_1_626 e) (ec12990_2713_1_766 e)

private theorem ec12990_2713_1_784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_2713_1_170)) (Nat.mul (nat_lit 100) ec12990_2713_1_299) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_656 e ec12990_2713_1_170 ec12990_2713_1_299 (nat_lit 100) (ec12990_2713_1_774 e)

private theorem ec12990_2713_1_785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec12990_2713_1_170) (Nat.mul (nat_lit 1) ec12990_2713_1_305) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_655 e ec12990_2713_1_170 ec12990_2713_1_305 (nat_lit 1) (ec12990_2713_1_776 e)

private theorem ec12990_2713_1_786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) (ec12990_2713_1_382 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_238 ec12990_2713_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_651 e ec12990_2713_1_60 (ec12990_2713_1_382 e) (ec12990_2713_1_430 e) (ec12990_2713_1_775 e)

private theorem ec12990_2713_1_787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_2713_1_382 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_238 ec12990_2713_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_648 e ec12990_2713_1_60 (ec12990_2713_1_382 e) (ec12990_2713_1_430 e) (ec12990_2713_1_775 e)

private theorem ec12990_2713_1_788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) ec12990_2713_1_60 (ec12990_2713_1_430 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_650 e ec12990_2713_1_60 (ec12990_2713_1_382 e) (ec12990_2713_1_430 e) (ec12990_2713_1_775 e)

private theorem ec12990_2713_1_789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) ec12990_2713_1_557 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_479 ec12990_2713_1_557) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_617 e ec12990_2713_1_479 ec12990_2713_1_557 Bool.false Bool.true (ec12990_2713_1_780 e ec_h0)

private theorem ec12990_2713_1_790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_251 e) ec12990_2713_1_25)) (Nat.add ec12990_2713_1_390 ec12990_2713_1_328) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_653 e (ec12990_2713_1_251 e) ec12990_2713_1_25 ec12990_2713_1_390 ec12990_2713_1_328 (ec12990_2713_1_648 e ec12990_2713_1_231 (ec12990_2713_1_251 e) (ec12990_2713_1_639 e) (ec12990_2713_1_649 e)) (ec12990_2713_1_758 e)

private theorem ec12990_2713_1_791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec12990_2713_1_374 e)) (Nat.mul (nat_lit 4) ec12990_2713_1_377) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_680 e (ec12990_2713_1_374 e) ec12990_2713_1_377 (nat_lit 4) (ec12990_2713_1_781 e)

private theorem ec12990_2713_1_792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_2713_1_207 e) (ec12990_2713_1_67 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_401 ec12990_2713_1_416) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_734 e (ec12990_2713_1_670 e ec12990_2713_1_258 (ec12990_2713_1_67 e) (ec12990_2713_1_664 e) (ec12990_2713_1_698 e))

private theorem ec12990_2713_1_793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (ec12990_2713_1_417 e) ec12990_2713_1_393 → @LT.lt Real Real.instLT (ec12990_2713_1_374 e) (ec12990_2713_1_417 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_375 ec12990_2713_1_393) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_678 e (ec12990_2713_1_374 e) (ec12990_2713_1_417 e) ec12990_2713_1_375 ec12990_2713_1_393 (ec12990_2713_1_783 e)

private theorem ec12990_2713_1_794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) ec12990_2713_1_68 ec12990_2713_1_269 → @LT.lt Real Real.instLT ec12990_2713_1_181 ec12990_2713_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_313 ec12990_2713_1_269) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_661 e ec12990_2713_1_181 ec12990_2713_1_68 ec12990_2713_1_313 ec12990_2713_1_269 (ec12990_2713_1_784 e)

private theorem ec12990_2713_1_795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_401 ec12990_2713_1_416) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_792 e (ec12990_2713_1_366 e ec_h0)

private theorem ec12990_2713_1_796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) (ec12990_2713_1_260 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_238 ec12990_2713_1_38) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_651 e ec12990_2713_1_38 (ec12990_2713_1_260 e) (ec12990_2713_1_286 e) (ec12990_2713_1_788 e)

private theorem ec12990_2713_1_797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) ec12990_2713_1_38 (ec12990_2713_1_286 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_650 e ec12990_2713_1_38 (ec12990_2713_1_260 e) (ec12990_2713_1_286 e) (ec12990_2713_1_788 e)

private theorem ec12990_2713_1_798 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_2713_1_260 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_238 ec12990_2713_1_38) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_648 e ec12990_2713_1_38 (ec12990_2713_1_260 e) (ec12990_2713_1_286 e) (ec12990_2713_1_788 e)

private theorem ec12990_2713_1_799 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) ec12990_2713_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_274 ec12990_2713_1_175) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_670 e ec12990_2713_1_175 ec12990_2713_1_24 (ec12990_2713_1_608 e) (ec12990_2713_1_782 e)

private theorem ec12990_2713_1_800 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) ec12990_2713_1_175 (ec12990_2713_1_608 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_673 e ec12990_2713_1_175 ec12990_2713_1_24 (ec12990_2713_1_608 e) (ec12990_2713_1_782 e)

private theorem ec12990_2713_1_801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_2713_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_274 ec12990_2713_1_175) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_671 e ec12990_2713_1_175 ec12990_2713_1_24 (ec12990_2713_1_608 e) (ec12990_2713_1_782 e)

private theorem ec12990_2713_1_802 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (ec12990_2713_1_423 e) ec12990_2713_1_320 → @LT.lt Real Real.instLT (ec12990_2713_1_382 e) (ec12990_2713_1_423 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_296 ec12990_2713_1_320) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_661 e (ec12990_2713_1_382 e) (ec12990_2713_1_423 e) ec12990_2713_1_296 ec12990_2713_1_320 (ec12990_2713_1_787 e)

private theorem ec12990_2713_1_803 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (ec12990_2713_1_382 e) ec12990_2713_1_288 → @Eq Real (ec12990_2713_1_382 e) (ec12990_2713_1_283 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_490 ec12990_2713_1_288) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_652 e (ec12990_2713_1_283 e) (ec12990_2713_1_382 e) ec12990_2713_1_490 ec12990_2713_1_288 (ec12990_2713_1_790 e)

private theorem ec12990_2713_1_804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_432 ec12990_2713_1_424) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_617 e ec12990_2713_1_432 ec12990_2713_1_424 Bool.false Bool.false (ec12990_2713_1_614 e ec12990_2713_1_426 Bool.false (nat_lit 97999) (ec12990_2713_1_620 e (ec12990_2713_1_179 e) (ec12990_2713_1_207 e) ec12990_2713_1_297 ec12990_2713_1_278 (ec12990_2713_1_610 e ec12990_2713_1_151 (ec12990_2713_1_179 e) (ec12990_2713_1_572 e) (ec12990_2713_1_694 e)) (ec12990_2713_1_612 e ec12990_2713_1_140 (ec12990_2713_1_207 e) (ec12990_2713_1_560 e) (ec12990_2713_1_697 e)) (ec12990_2713_1_196 e))) (ec12990_2713_1_614 e ec12990_2713_1_419 Bool.false (nat_lit 99) (ec12990_2713_1_621 e (ec12990_2713_1_201 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec12990_2713_1_67 e)) ec12990_2713_1_233 ec12990_2713_1_315 (ec12990_2713_1_610 e ec12990_2713_1_65 (ec12990_2713_1_201 e) (ec12990_2713_1_428 e) (ec12990_2713_1_706 e)) (ec12990_2713_1_618 e (ec12990_2713_1_67 e) ec12990_2713_1_307 (nat_lit 20) (ec12990_2713_1_693 e)) (ec12990_2713_1_144 e).2.1))

private theorem ec12990_2713_1_805 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) (ec12990_2713_1_203 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_238 ec12990_2713_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_651 e ec12990_2713_1_1 (ec12990_2713_1_203 e) ec12990_2713_1_107 (ec12990_2713_1_797 e)

private theorem ec12990_2713_1_806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_2713_1_203 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_238 ec12990_2713_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_648 e ec12990_2713_1_1 (ec12990_2713_1_203 e) ec12990_2713_1_107 (ec12990_2713_1_797 e)

private theorem ec12990_2713_1_807 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) ec12990_2713_1_1 ec12990_2713_1_107 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_650 e ec12990_2713_1_1 (ec12990_2713_1_203 e) ec12990_2713_1_107 (ec12990_2713_1_797 e)

private theorem ec12990_2713_1_808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) ec12990_2713_1_188 ec12990_2713_1_317 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_260 e) ec12990_2713_1_188) (Nat.add ec12990_2713_1_273 ec12990_2713_1_317) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_659 e (ec12990_2713_1_260 e) ec12990_2713_1_188 ec12990_2713_1_273 ec12990_2713_1_317 (ec12990_2713_1_796 e)

private theorem ec12990_2713_1_809 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (ec12990_2713_1_256 e) ec12990_2713_1_354 → @LE.le Real Real.instLE (ec12990_2713_1_260 e) (ec12990_2713_1_256 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_277 ec12990_2713_1_354) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_654 e (ec12990_2713_1_260 e) (ec12990_2713_1_256 e) ec12990_2713_1_277 ec12990_2713_1_354 (ec12990_2713_1_798 e)

private theorem ec12990_2713_1_810 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.mul (Nat.succ (nat_lit 6553599999)) ec12990_2713_1_528) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_684 e ec12990_2713_1_528 Bool.false (nat_lit 6553599999) (ec12990_2713_1_795 e ec_h0)

private theorem ec12990_2713_1_811 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_2713_1_24) (Nat.mul (nat_lit 2) ec12990_2713_1_371) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_680 e ec12990_2713_1_24 ec12990_2713_1_371 (nat_lit 2) (ec12990_2713_1_799 e)

private theorem ec12990_2713_1_812 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) ec12990_2713_1_170 ec12990_2713_1_334 → @Eq Real ec12990_2713_1_24 ec12990_2713_1_170 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_373 ec12990_2713_1_334) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_675 e ec12990_2713_1_24 ec12990_2713_1_170 ec12990_2713_1_373 ec12990_2713_1_334 (ec12990_2713_1_801 e)

private theorem ec12990_2713_1_813 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_199 e) (ec12990_2713_1_43 e)) (Nat.add ec12990_2713_1_360 ec12990_2713_1_345) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_659 e (ec12990_2713_1_199 e) (ec12990_2713_1_43 e) ec12990_2713_1_360 ec12990_2713_1_345 (ec12990_2713_1_651 e ec12990_2713_1_184 (ec12990_2713_1_199 e) (ec12990_2713_1_625 e) (ec12990_2713_1_708 e)) (ec12990_2713_1_651 e ec12990_2713_1_159 (ec12990_2713_1_43 e) (ec12990_2713_1_601 e) (ec12990_2713_1_714 e))

private theorem ec12990_2713_1_814 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_2713_1_254 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_201 e) (ec12990_2713_1_43 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_221 ec12990_2713_1_397) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_621 e (ec12990_2713_1_254 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_201 e) (ec12990_2713_1_43 e)) ec12990_2713_1_221 ec12990_2713_1_397 (ec12990_2713_1_610 e ec12990_2713_1_44 (ec12990_2713_1_254 e) (ec12990_2713_1_294 e) (ec12990_2713_1_707 e)) (ec12990_2713_1_730 e)

private theorem ec12990_2713_1_815 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) ec12990_2713_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_274 ec12990_2713_1_166) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_670 e ec12990_2713_1_166 ec12990_2713_1_28 (ec12990_2713_1_606 e) (ec12990_2713_1_800 e)

private theorem ec12990_2713_1_816 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_2713_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_274 ec12990_2713_1_166) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_671 e ec12990_2713_1_166 ec12990_2713_1_28 (ec12990_2713_1_606 e) (ec12990_2713_1_800 e)

private theorem ec12990_2713_1_817 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) ec12990_2713_1_166 (ec12990_2713_1_606 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_673 e ec12990_2713_1_166 ec12990_2713_1_28 (ec12990_2713_1_606 e) (ec12990_2713_1_800 e)

private theorem ec12990_2713_1_818 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) ec12990_2713_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_238 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_651 e (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7304910653188982441134000)) (ec12990_2713_1_807 e)

private theorem ec12990_2713_1_819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_2713_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_238 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_648 e (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7304910653188982441134000)) (ec12990_2713_1_807 e)

private theorem ec12990_2713_1_820 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_221 ec12990_2713_1_397) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_814 e ((ec12990_2713_1_216 e).2.2.2.2.2.2.2.2.2.2.1 ((ec12990_2713_1_216 e).1 ((ec12990_2713_1_144 e).1 (ec12990_2713_1_367 e ec_h0)) (ec12990_2713_1_141 e ec_h0)))

private theorem ec12990_2713_1_821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_2713_1_43 e)) ec12990_2713_1_346 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_203 e) (ec12990_2713_1_43 e))) (Nat.add ec12990_2713_1_267 ec12990_2713_1_346) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_653 e (ec12990_2713_1_203 e) (ec12990_2713_1_43 e) ec12990_2713_1_267 ec12990_2713_1_346 (ec12990_2713_1_806 e)

private theorem ec12990_2713_1_822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.mul (Nat.succ (nat_lit 99)) ec12990_2713_1_452) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_614 e ec12990_2713_1_452 Bool.false (nat_lit 99) (ec12990_2713_1_820 e ec_h0)

private theorem ec12990_2713_1_823 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_2713_1_45) (Nat.mul (nat_lit 70) ec12990_2713_1_255) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_655 e ec12990_2713_1_45 ec12990_2713_1_255 (nat_lit 70) (ec12990_2713_1_818 e)

private theorem ec12990_2713_1_824 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_2713_1_45)) (Nat.mul (nat_lit 18446744073709551616) ec12990_2713_1_257) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_656 e ec12990_2713_1_45 ec12990_2713_1_257 (nat_lit 18446744073709551616) (ec12990_2713_1_819 e)

private theorem ec12990_2713_1_825 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) ec12990_2713_1_591 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_529 ec12990_2713_1_591) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_677 e ec12990_2713_1_529 ec12990_2713_1_591 Bool.false Bool.false (ec12990_2713_1_810 e ec_h0)

private theorem ec12990_2713_1_826 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_2713_1_28)) ec12990_2713_1_363 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec12990_2713_1_672 e) ec12990_2713_1_28 ec12990_2713_1_363 (ec12990_2713_1_815 e)

private theorem ec12990_2713_1_827 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) ec12990_2713_1_54 ec12990_2713_1_379 → @Eq Real ec12990_2713_1_28 ec12990_2713_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_365 ec12990_2713_1_379) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_675 e ec12990_2713_1_28 ec12990_2713_1_54 ec12990_2713_1_365 ec12990_2713_1_379 (ec12990_2713_1_816 e)

private theorem ec12990_2713_1_828 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_2713_1_246 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_274 ec12990_2713_1_150) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_671 e ec12990_2713_1_150 (ec12990_2713_1_246 e) (ec12990_2713_1_594 e) (ec12990_2713_1_817 e)

private theorem ec12990_2713_1_829 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (ec12990_2713_1_246 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_274 ec12990_2713_1_150) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_670 e ec12990_2713_1_150 (ec12990_2713_1_246 e) (ec12990_2713_1_594 e) (ec12990_2713_1_817 e)

private theorem ec12990_2713_1_830 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) ec12990_2713_1_150 (ec12990_2713_1_594 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_673 e ec12990_2713_1_150 (ec12990_2713_1_246 e) (ec12990_2713_1_594 e) (ec12990_2713_1_817 e)

private theorem ec12990_2713_1_831 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2713_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add (nat_lit 0) ec12990_2713_1_255) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_661 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2713_1_45 (nat_lit 0) ec12990_2713_1_255 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_2713_1_647 e)) (ec12990_2713_1_818 e)

private theorem ec12990_2713_1_832 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add (nat_lit 0) ec12990_2713_1_255) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_831 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec12990_2713_1_833 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (ec12990_2713_1_179 e) ec12990_2713_1_370 → @LT.lt Real Real.instLT ec12990_2713_1_75 (ec12990_2713_1_179 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_264 ec12990_2713_1_370) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_661 e ec12990_2713_1_75 (ec12990_2713_1_179 e) ec12990_2713_1_264 ec12990_2713_1_370 (ec12990_2713_1_824 e)

private theorem ec12990_2713_1_834 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_2713_1_207 e) (ec12990_2713_1_179 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_405 ec12990_2713_1_400) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_681 e (ec12990_2713_1_179 e) (ec12990_2713_1_207 e) ec12990_2713_1_405 ec12990_2713_1_400 (ec12990_2713_1_671 e ec12990_2713_1_232 (ec12990_2713_1_179 e) (ec12990_2713_1_646 e) (ec12990_2713_1_710 e)) (ec12990_2713_1_721 e)

private theorem ec12990_2713_1_835 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_405 ec12990_2713_1_400) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_834 e (ec12990_2713_1_196 e)

private theorem ec12990_2713_1_836 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) ec12990_2713_1_25 ec12990_2713_1_352 → @Eq Real ec12990_2713_1_25 ec12990_2713_1_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_363 ec12990_2713_1_352) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_681 e ec12990_2713_1_31 ec12990_2713_1_25 ec12990_2713_1_363 ec12990_2713_1_352 (ec12990_2713_1_826 e)

private theorem ec12990_2713_1_837 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.mul (Nat.succ (nat_lit 1826227663297245609983789)) ec12990_2713_1_261) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_657 e ec12990_2713_1_261 Bool.true (nat_lit 1826227663297245609983789) (ec12990_2713_1_832 e)

private theorem ec12990_2713_1_838 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) ec12990_2713_1_132 (ec12990_2713_1_588 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_673 e ec12990_2713_1_132 ec12990_2713_1_25 (ec12990_2713_1_588 e) (ec12990_2713_1_830 e)

private theorem ec12990_2713_1_839 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_2713_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_274 ec12990_2713_1_132) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_671 e ec12990_2713_1_132 ec12990_2713_1_25 (ec12990_2713_1_588 e) (ec12990_2713_1_830 e)

private theorem ec12990_2713_1_840 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) ec12990_2713_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_274 ec12990_2713_1_132) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_670 e ec12990_2713_1_132 ec12990_2713_1_25 (ec12990_2713_1_588 e) (ec12990_2713_1_830 e)

private theorem ec12990_2713_1_841 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.mul (Nat.succ (nat_lit 6553599999)) ec12990_2713_1_524) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_684 e ec12990_2713_1_524 Bool.false (nat_lit 6553599999) (ec12990_2713_1_835 e)

private theorem ec12990_2713_1_842 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_224 ec12990_2713_1_287) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_723 e (ec12990_2713_1_736 e ec_h0)

private theorem ec12990_2713_1_843 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) ec12990_2713_1_129 (ec12990_2713_1_570 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_673 e ec12990_2713_1_129 (ec12990_2713_1_259 e) (ec12990_2713_1_570 e) (ec12990_2713_1_838 e)

private theorem ec12990_2713_1_844 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_2713_1_259 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_274 ec12990_2713_1_129) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_671 e ec12990_2713_1_129 (ec12990_2713_1_259 e) (ec12990_2713_1_570 e) (ec12990_2713_1_838 e)

private theorem ec12990_2713_1_845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (ec12990_2713_1_259 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_274 ec12990_2713_1_129) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_670 e ec12990_2713_1_129 (ec12990_2713_1_259 e) (ec12990_2713_1_570 e) (ec12990_2713_1_838 e)

private theorem ec12990_2713_1_846 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_2713_1_203 e) (ec12990_2713_1_98 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_389 ec12990_2713_1_262) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_652 e (ec12990_2713_1_98 e) (ec12990_2713_1_203 e) ec12990_2713_1_389 ec12990_2713_1_262 (ec12990_2713_1_656 e (ec12990_2713_1_67 e) ec12990_2713_1_378 (nat_lit 1000) (ec12990_2713_1_648 e ec12990_2713_1_222 (ec12990_2713_1_67 e) (ec12990_2713_1_637 e) (ec12990_2713_1_696 e))) (ec12990_2713_1_805 e)

private theorem ec12990_2713_1_847 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.mul (Nat.succ (nat_lit 97999)) ec12990_2713_1_404) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_614 e ec12990_2713_1_404 Bool.true (nat_lit 97999) (ec12990_2713_1_842 e ec_h0)

private theorem ec12990_2713_1_848 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_389 ec12990_2713_1_262) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_846 e (ec12990_2713_1_155 e)

private theorem ec12990_2713_1_849 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) ec12990_2713_1_526 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_527 ec12990_2713_1_526) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_677 e ec12990_2713_1_527 ec12990_2713_1_526 Bool.false Bool.false (ec12990_2713_1_841 e)

private theorem ec12990_2713_1_850 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) ec12990_2713_1_503 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_413 ec12990_2713_1_503) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_617 e ec12990_2713_1_413 ec12990_2713_1_503 Bool.true Bool.false (ec12990_2713_1_847 e ec_h0)

private theorem ec12990_2713_1_851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec12990_2713_1_259 e))) (Nat.mul (nat_lit 8) ec12990_2713_1_348) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_682 e (ec12990_2713_1_259 e) ec12990_2713_1_348 (nat_lit 8) (ec12990_2713_1_844 e)

private theorem ec12990_2713_1_852 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (ec12990_2713_1_246 e) ec12990_2713_1_359 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_259 e) (ec12990_2713_1_246 e)) (Nat.add ec12990_2713_1_349 ec12990_2713_1_359) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_683 e (ec12990_2713_1_259 e) (ec12990_2713_1_246 e) ec12990_2713_1_349 ec12990_2713_1_359 (ec12990_2713_1_845 e)

private theorem ec12990_2713_1_853 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_2713_1_423 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_274 ec12990_2713_1_106) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_671 e ec12990_2713_1_106 (ec12990_2713_1_423 e) (ec12990_2713_1_537 e) (ec12990_2713_1_843 e)

private theorem ec12990_2713_1_854 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) ec12990_2713_1_106 (ec12990_2713_1_537 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_673 e ec12990_2713_1_106 (ec12990_2713_1_423 e) (ec12990_2713_1_537 e) (ec12990_2713_1_843 e)

private theorem ec12990_2713_1_855 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (ec12990_2713_1_423 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_274 ec12990_2713_1_106) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_670 e ec12990_2713_1_106 (ec12990_2713_1_423 e) (ec12990_2713_1_537 e) (ec12990_2713_1_843 e)

private theorem ec12990_2713_1_856 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.mul (Nat.succ (nat_lit 99)) ec12990_2713_1_472) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_657 e ec12990_2713_1_472 Bool.false (nat_lit 99) (ec12990_2713_1_848 e)

private theorem ec12990_2713_1_857 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (Nat.add (Nat.add ec12990_2713_1_685 ec12990_2713_1_691) (Nat.mul (Nat.succ n) (Nat.add (ec12990_2713_1_284 ec12990_2713_1_150) (nat_lit 0))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (Nat.add ec12990_2713_1_685 ec12990_2713_1_691) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_246 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) (Nat.add ec12990_2713_1_685 ec12990_2713_1_691) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_246 e) (nat_lit 0) (ec12990_2713_1_284 ec12990_2713_1_150) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec12990_2713_1_672 e)) (ec12990_2713_1_828 e)

private theorem ec12990_2713_1_858 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (Nat.add (Nat.add ec12990_2713_1_685 ec12990_2713_1_691) (Nat.mul (Nat.succ (nat_lit 199)) (Nat.add (ec12990_2713_1_284 ec12990_2713_1_150) (nat_lit 0))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (Nat.add ec12990_2713_1_685 ec12990_2713_1_691) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_246 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_857 e (nat_lit 199)

private theorem ec12990_2713_1_859 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (Nat.add ec12990_2713_1_685 ec12990_2713_1_691) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_246 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_858 e ((by decide +kernel))

private theorem ec12990_2713_1_860 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_2713_1_28 ec12990_2713_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_332 ec12990_2713_1_347) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_755 e (ec12990_2713_1_737 e)

private theorem ec12990_2713_1_861 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_332 ec12990_2713_1_347) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_860 e ec12990_2713_1_79

private theorem ec12990_2713_1_862 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_2713_1_381 e) (ec12990_2713_1_244 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_410 ec12990_2713_1_384) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_681 e (ec12990_2713_1_244 e) (ec12990_2713_1_381 e) ec12990_2713_1_410 ec12990_2713_1_384 (ec12990_2713_1_671 e ec12990_2713_1_240 (ec12990_2713_1_244 e) (ec12990_2713_1_662 e) (ec12990_2713_1_705 e)) (ec12990_2713_1_791 e)

private theorem ec12990_2713_1_863 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (ec12990_2713_1_244 e) ec12990_2713_1_412 → @LT.lt Real Real.instLT (ec12990_2713_1_270 e) (ec12990_2713_1_244 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_353 ec12990_2713_1_412) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_678 e (ec12990_2713_1_270 e) (ec12990_2713_1_244 e) ec12990_2713_1_353 ec12990_2713_1_412 (ec12990_2713_1_851 e)

private theorem ec12990_2713_1_864 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_2713_1_423 e))) (Nat.mul (nat_lit 65536) ec12990_2713_1_338) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_682 e (ec12990_2713_1_423 e) ec12990_2713_1_338 (nat_lit 65536) (ec12990_2713_1_853 e)

private theorem ec12990_2713_1_865 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_410 ec12990_2713_1_384) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_862 e (ec12990_2713_1_548 e)

private theorem ec12990_2713_1_866 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) ec12990_2713_1_93 (ec12990_2713_1_514 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_673 e ec12990_2713_1_93 ec12990_2713_1_170 (ec12990_2713_1_514 e) (ec12990_2713_1_854 e)

private theorem ec12990_2713_1_867 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_2713_1_170) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_274 ec12990_2713_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_671 e ec12990_2713_1_93 ec12990_2713_1_170 (ec12990_2713_1_514 e) (ec12990_2713_1_854 e)

private theorem ec12990_2713_1_868 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) ec12990_2713_1_170 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_274 ec12990_2713_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_670 e ec12990_2713_1_93 ec12990_2713_1_170 (ec12990_2713_1_514 e) (ec12990_2713_1_854 e)

private theorem ec12990_2713_1_869 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec12990_2713_1_75 (ec12990_2713_1_179 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_264 ec12990_2713_1_370) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_833 e (ec12990_2713_1_651 e ec12990_2713_1_211 (ec12990_2713_1_179 e) (ec12990_2713_1_633 e) (ec12990_2713_1_700 e))

private theorem ec12990_2713_1_870 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_251 e) ec12990_2713_1_25)) (Nat.add ec12990_2713_1_420 ec12990_2713_1_356) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_676 e (ec12990_2713_1_251 e) ec12990_2713_1_25 ec12990_2713_1_420 ec12990_2713_1_356 (ec12990_2713_1_671 e ec12990_2713_1_268 (ec12990_2713_1_251 e) (ec12990_2713_1_667 e) (ec12990_2713_1_669 e)) (ec12990_2713_1_839 e)

private theorem ec12990_2713_1_871 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.mul (Nat.succ (nat_lit 99)) ec12990_2713_1_473) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_657 e ec12990_2713_1_473 Bool.false (nat_lit 99) (ec12990_2713_1_861 e)

private theorem ec12990_2713_1_872 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_2713_1_170)) (Nat.mul (nat_lit 100) ec12990_2713_1_333) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_682 e ec12990_2713_1_170 ec12990_2713_1_333 (nat_lit 100) (ec12990_2713_1_867 e)

private theorem ec12990_2713_1_873 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.mul (Nat.succ (nat_lit 24)) ec12990_2713_1_523) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_684 e ec12990_2713_1_523 Bool.false (nat_lit 24) (ec12990_2713_1_865 e)

private theorem ec12990_2713_1_874 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) ec12990_2713_1_55 (ec12990_2713_1_358 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_673 e ec12990_2713_1_55 (ec12990_2713_1_382 e) (ec12990_2713_1_358 e) (ec12990_2713_1_866 e)

private theorem ec12990_2713_1_875 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (ec12990_2713_1_382 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_274 ec12990_2713_1_55) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_670 e ec12990_2713_1_55 (ec12990_2713_1_382 e) (ec12990_2713_1_358 e) (ec12990_2713_1_866 e)

private theorem ec12990_2713_1_876 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_2713_1_382 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_274 ec12990_2713_1_55) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_671 e ec12990_2713_1_55 (ec12990_2713_1_382 e) (ec12990_2713_1_358 e) (ec12990_2713_1_866 e)

private theorem ec12990_2713_1_877 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_441 ec12990_2713_1_469) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_617 e ec12990_2713_1_441 ec12990_2713_1_469 Bool.false Bool.false (ec12990_2713_1_614 e ec12990_2713_1_427 Bool.false (nat_lit 97999) (ec12990_2713_1_616 e (ec12990_2713_1_207 e) (ec12990_2713_1_67 e) ec12990_2713_1_276 ec12990_2713_1_307 (ec12990_2713_1_610 e ec12990_2713_1_140 (ec12990_2713_1_207 e) (ec12990_2713_1_560 e) (ec12990_2713_1_697 e)) (ec12990_2713_1_693 e) (ec12990_2713_1_366 e ec_h0))) (ec12990_2713_1_822 e ec_h0)

private theorem ec12990_2713_1_878 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_417 e) ec12990_2713_1_72) ec12990_2713_1_478 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_2713_1_423 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_417 e) ec12990_2713_1_72) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_350 ec12990_2713_1_478) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_678 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_2713_1_423 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_417 e) ec12990_2713_1_72) ec12990_2713_1_350 ec12990_2713_1_478 (ec12990_2713_1_864 e)

private theorem ec12990_2713_1_879 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_2713_1_260 e) (ec12990_2713_1_256 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_277 ec12990_2713_1_354) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_809 e (ec12990_2713_1_651 e ec12990_2713_1_171 (ec12990_2713_1_256 e) (ec12990_2713_1_605 e) (ec12990_2713_1_713 e))

private theorem ec12990_2713_1_880 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (ec12990_2713_1_382 e) ec12990_2713_1_326 → @Eq Real (ec12990_2713_1_382 e) (ec12990_2713_1_283 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_520 ec12990_2713_1_326) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_681 e (ec12990_2713_1_283 e) (ec12990_2713_1_382 e) ec12990_2713_1_520 ec12990_2713_1_326 (ec12990_2713_1_870 e)

private theorem ec12990_2713_1_881 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_2713_1_25 ec12990_2713_1_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_331 ec12990_2713_1_329) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_762 e (ec12990_2713_1_760 e)

private theorem ec12990_2713_1_882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_331 ec12990_2713_1_329) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_881 e ec12990_2713_1_3

private theorem ec12990_2713_1_883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_2713_1_24 ec12990_2713_1_170 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_342 ec12990_2713_1_305) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_738 e (ec12990_2713_1_776 e)

private theorem ec12990_2713_1_884 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_342 ec12990_2713_1_305) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_883 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec12990_2713_1_885 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) ec12990_2713_1_40 (ec12990_2713_1_289 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_673 e ec12990_2713_1_40 ec12990_2713_1_69 (ec12990_2713_1_289 e) (ec12990_2713_1_874 e)

private theorem ec12990_2713_1_886 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) ec12990_2713_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_274 ec12990_2713_1_40) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_670 e ec12990_2713_1_40 ec12990_2713_1_69 (ec12990_2713_1_289 e) (ec12990_2713_1_874 e)

private theorem ec12990_2713_1_887 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_2713_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_274 ec12990_2713_1_40) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_671 e ec12990_2713_1_40 ec12990_2713_1_69 (ec12990_2713_1_289 e) (ec12990_2713_1_874 e)

private theorem ec12990_2713_1_888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) ec12990_2713_1_68 ec12990_2713_1_304 → @LT.lt Real Real.instLT ec12990_2713_1_181 ec12990_2713_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_339 ec12990_2713_1_304) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_678 e ec12990_2713_1_181 ec12990_2713_1_68 ec12990_2713_1_339 ec12990_2713_1_304 (ec12990_2713_1_872 e)

private theorem ec12990_2713_1_889 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (ec12990_2713_1_423 e) ec12990_2713_1_340 → @LT.lt Real Real.instLT (ec12990_2713_1_382 e) (ec12990_2713_1_423 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_330 ec12990_2713_1_340) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_678 e (ec12990_2713_1_382 e) (ec12990_2713_1_423 e) ec12990_2713_1_330 ec12990_2713_1_340 (ec12990_2713_1_876 e)

private theorem ec12990_2713_1_890 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.mul (Nat.succ (nat_lit 99)) ec12990_2713_1_451) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_657 e ec12990_2713_1_451 Bool.false (nat_lit 99) (ec12990_2713_1_882 e)

private theorem ec12990_2713_1_891 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.mul (Nat.succ (nat_lit 199)) ec12990_2713_1_447) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_657 e ec12990_2713_1_447 Bool.false (nat_lit 199) (ec12990_2713_1_884 e)

private theorem ec12990_2713_1_892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_2713_1_256 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_199 e) (ec12990_2713_1_43 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_355 ec12990_2713_1_481) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_660 e (ec12990_2713_1_256 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_199 e) (ec12990_2713_1_43 e)) ec12990_2713_1_355 ec12990_2713_1_481 (ec12990_2713_1_648 e ec12990_2713_1_171 (ec12990_2713_1_256 e) (ec12990_2713_1_605 e) (ec12990_2713_1_713 e)) (ec12990_2713_1_813 e)

private theorem ec12990_2713_1_893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_355 ec12990_2713_1_481) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_892 e ((ec12990_2713_1_214 e).2.2.2.2.2.2.2.2.2.2.1 ((ec12990_2713_1_214 e).1 ((ec12990_2713_1_145 e).1 (ec12990_2713_1_367 e ec_h0)) (ec12990_2713_1_141 e ec_h0)))

private theorem ec12990_2713_1_894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_2713_1_203 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_274 ec12990_2713_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_671 e ec12990_2713_1_0 (ec12990_2713_1_203 e) ec12990_2713_1_101 (ec12990_2713_1_885 e)

private theorem ec12990_2713_1_895 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (ec12990_2713_1_203 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_274 ec12990_2713_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_670 e ec12990_2713_1_0 (ec12990_2713_1_203 e) ec12990_2713_1_101 (ec12990_2713_1_885 e)

private theorem ec12990_2713_1_896 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e) ec12990_2713_1_0 ec12990_2713_1_101 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_673 e ec12990_2713_1_0 (ec12990_2713_1_203 e) ec12990_2713_1_101 (ec12990_2713_1_885 e)

private theorem ec12990_2713_1_897 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_203 e) (ec12990_2713_1_43 e))) (Nat.add ec12990_2713_1_267 ec12990_2713_1_346) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_821 e (ec12990_2713_1_648 e ec12990_2713_1_159 (ec12990_2713_1_43 e) (ec12990_2713_1_601 e) (ec12990_2713_1_714 e))

private theorem ec12990_2713_1_898 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (ec12990_2713_1_43 e) ec12990_2713_1_398 → @LE.le Real Real.instLE ec12990_2713_1_69 (ec12990_2713_1_43 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_319 ec12990_2713_1_398) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_674 e ec12990_2713_1_69 (ec12990_2713_1_43 e) ec12990_2713_1_319 ec12990_2713_1_398 (ec12990_2713_1_887 e)

private theorem ec12990_2713_1_899 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) ec12990_2713_1_476 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_468 ec12990_2713_1_476) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_658 e ec12990_2713_1_468 ec12990_2713_1_476 Bool.false Bool.false (ec12990_2713_1_890 e)

private theorem ec12990_2713_1_900 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) ec12990_2713_1_511 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_463 ec12990_2713_1_511) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_658 e ec12990_2713_1_463 ec12990_2713_1_511 Bool.false Bool.false (ec12990_2713_1_891 e)

private theorem ec12990_2713_1_901 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.mul (Nat.succ (nat_lit 99)) ec12990_2713_1_542) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_657 e ec12990_2713_1_542 Bool.false (nat_lit 99) (ec12990_2713_1_893 e ec_h0)

private theorem ec12990_2713_1_902 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (ec12990_2713_1_251 e) ec12990_2713_1_388 → @Eq Real (ec12990_2713_1_251 e) (ec12990_2713_1_229 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_445 ec12990_2713_1_388) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_652 e (ec12990_2713_1_229 e) (ec12990_2713_1_251 e) ec12990_2713_1_445 ec12990_2713_1_388 (ec12990_2713_1_897 e)

private theorem ec12990_2713_1_903 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) ec12990_2713_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_274 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_670 e (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669961428175700)) (ec12990_2713_1_896 e)

private theorem ec12990_2713_1_904 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669961428175700) ec12990_2713_1_274 (ec12990_2713_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_2713_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_274 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_671 e (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669961428175700)) (ec12990_2713_1_896 e)

private theorem ec12990_2713_1_905 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_2713_1_69 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add (nat_lit 0) ec12990_2713_1_316) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_681 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2713_1_69 (nat_lit 0) ec12990_2713_1_316 (ec12990_2713_1_679 e) (ec12990_2713_1_886 e)

private theorem ec12990_2713_1_906 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add (nat_lit 0) ec12990_2713_1_316) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_905 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec12990_2713_1_907 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_2713_1_43 e)) ec12990_2713_1_399 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_203 e) (ec12990_2713_1_43 e))) (Nat.add ec12990_2713_1_301 ec12990_2713_1_399) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_676 e (ec12990_2713_1_203 e) (ec12990_2713_1_43 e) ec12990_2713_1_301 ec12990_2713_1_399 (ec12990_2713_1_894 e)

private theorem ec12990_2713_1_908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) ec12990_2713_1_536 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_543 ec12990_2713_1_536) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_658 e ec12990_2713_1_543 ec12990_2713_1_536 Bool.false Bool.false (ec12990_2713_1_901 e ec_h0)

private theorem ec12990_2713_1_909 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_2713_1_45) (Nat.mul (nat_lit 1048576) ec12990_2713_1_285) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_686 e (nat_lit 1048576) (ec12990_2713_1_903 e)

private theorem ec12990_2713_1_910 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec12990_2713_1_45)) (Nat.mul (nat_lit 18446744073709551616) ec12990_2713_1_291) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_682 e ec12990_2713_1_45 ec12990_2713_1_291 (nat_lit 18446744073709551616) (ec12990_2713_1_904 e)

private theorem ec12990_2713_1_911 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_2713_1_45) (Nat.mul (nat_lit 70) ec12990_2713_1_285) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_686 e (nat_lit 70) (ec12990_2713_1_903 e)

private theorem ec12990_2713_1_912 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.mul (Nat.succ (nat_lit 6553599)) ec12990_2713_1_327) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_684 e ec12990_2713_1_327 Bool.false (nat_lit 6553599) (ec12990_2713_1_906 e)

private theorem ec12990_2713_1_913 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_2713_1_374 e) (ec12990_2713_1_417 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_375 ec12990_2713_1_393) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_793 e (ec12990_2713_1_765 e)

private theorem ec12990_2713_1_914 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_2713_1_382 e) (ec12990_2713_1_423 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_296 ec12990_2713_1_320) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_802 e (ec12990_2713_1_770 e)

private theorem ec12990_2713_1_915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_409 ec12990_2713_1_539) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_763 e (ec12990_2713_1_804 e)

private theorem ec12990_2713_1_916 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2713_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add (nat_lit 0) ec12990_2713_1_285) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_678 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2713_1_45 (nat_lit 0) ec12990_2713_1_285 (ec12990_2713_1_679 e) (ec12990_2713_1_903 e)

private theorem ec12990_2713_1_917 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add (nat_lit 0) ec12990_2713_1_285) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_916 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec12990_2713_1_918 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_2713_1_251 e) (ec12990_2713_1_229 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_445 ec12990_2713_1_388) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_902 e (ec12990_2713_1_651 e ec12990_2713_1_231 (ec12990_2713_1_251 e) (ec12990_2713_1_639 e) (ec12990_2713_1_649 e))

private theorem ec12990_2713_1_919 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (ec12990_2713_1_179 e) ec12990_2713_1_406 → @LT.lt Real Real.instLT ec12990_2713_1_75 (ec12990_2713_1_179 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_300 ec12990_2713_1_406) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_678 e ec12990_2713_1_75 (ec12990_2713_1_179 e) ec12990_2713_1_300 ec12990_2713_1_406 (ec12990_2713_1_910 e)

private theorem ec12990_2713_1_920 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) ec12990_2713_1_458 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_335 ec12990_2713_1_458) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_677 e ec12990_2713_1_335 ec12990_2713_1_458 Bool.false Bool.true (ec12990_2713_1_912 e)

private theorem ec12990_2713_1_921 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_445 ec12990_2713_1_388) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_918 e (ec12990_2713_1_532 e ec_h0)

private theorem ec12990_2713_1_922 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_2713_1_270 e) (ec12990_2713_1_244 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_353 ec12990_2713_1_412) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_863 e (ec12990_2713_1_670 e ec12990_2713_1_240 (ec12990_2713_1_244 e) (ec12990_2713_1_662 e) (ec12990_2713_1_705 e))

private theorem ec12990_2713_1_923 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.mul (Nat.succ (nat_lit 120892581961462917470503567359)) ec12990_2713_1_306) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_684 e ec12990_2713_1_306 Bool.true (nat_lit 120892581961462917470503567359) (ec12990_2713_1_917 e)

private theorem ec12990_2713_1_924 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.mul (Nat.succ (nat_lit 99)) ec12990_2713_1_533) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_657 e ec12990_2713_1_533 Bool.false (nat_lit 99) (ec12990_2713_1_921 e ec_h0)

private theorem ec12990_2713_1_925 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_2713_1_382 e) (ec12990_2713_1_283 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_490 ec12990_2713_1_288) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_803 e (ec12990_2713_1_786 e)

private theorem ec12990_2713_1_926 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_490 ec12990_2713_1_288) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_925 e (ec12990_2713_1_592 e ec_h0)

private theorem ec12990_2713_1_927 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_647 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_260 e) ec12990_2713_1_188) (Nat.add ec12990_2713_1_273 ec12990_2713_1_317) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_808 e (ec12990_2713_1_785 e)

private theorem ec12990_2713_1_928 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.mul (Nat.succ (nat_lit 99)) ec12990_2713_1_531) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_657 e ec12990_2713_1_531 Bool.false (nat_lit 99) (ec12990_2713_1_926 e ec_h0)

private theorem ec12990_2713_1_929 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) ec12990_2713_1_444 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_535 ec12990_2713_1_444) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_658 e ec12990_2713_1_535 ec12990_2713_1_444 Bool.false Bool.true (ec12990_2713_1_928 e ec_h0)

private theorem ec12990_2713_1_930 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_2713_1_203 e) (ec12990_2713_1_98 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_421 ec12990_2713_1_303) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_681 e (ec12990_2713_1_98 e) (ec12990_2713_1_203 e) ec12990_2713_1_421 ec12990_2713_1_303 (ec12990_2713_1_682 e (ec12990_2713_1_67 e) ec12990_2713_1_415 (nat_lit 1000) (ec12990_2713_1_671 e ec12990_2713_1_258 (ec12990_2713_1_67 e) (ec12990_2713_1_664 e) (ec12990_2713_1_698 e))) (ec12990_2713_1_895 e)

private theorem ec12990_2713_1_931 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_421 ec12990_2713_1_303) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_930 e (ec12990_2713_1_155 e)

private theorem ec12990_2713_1_932 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec12990_2713_1_181 ec12990_2713_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_313 ec12990_2713_1_269) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_794 e (ec12990_2713_1_823 e)

private theorem ec12990_2713_1_933 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_313 ec12990_2713_1_269) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_932 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec12990_2713_1_934 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_264 ec12990_2713_1_370) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_869 e (ec12990_2713_1_736 e ec_h0)

private theorem ec12990_2713_1_935 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.mul (Nat.succ (nat_lit 2)) ec12990_2713_1_429) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_657 e ec12990_2713_1_429 Bool.true (nat_lit 2) (ec12990_2713_1_933 e)

private theorem ec12990_2713_1_936 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.mul (Nat.succ (nat_lit 6553599)) ec12990_2713_1_501) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_684 e ec12990_2713_1_501 Bool.false (nat_lit 6553599) (ec12990_2713_1_931 e)

private theorem ec12990_2713_1_937 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_2713_1_28 ec12990_2713_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_365 ec12990_2713_1_379) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_827 e (ec12990_2713_1_811 e)

private theorem ec12990_2713_1_938 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_365 ec12990_2713_1_379) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_937 e ec12990_2713_1_79

private theorem ec12990_2713_1_939 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.mul (Nat.succ (nat_lit 98999)) ec12990_2713_1_466) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_657 e ec12990_2713_1_466 Bool.true (nat_lit 98999) (ec12990_2713_1_934 e ec_h0)

private theorem ec12990_2713_1_940 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) ec12990_2713_1_510 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_440 ec12990_2713_1_510) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_658 e ec12990_2713_1_440 ec12990_2713_1_510 Bool.true Bool.false (ec12990_2713_1_935 e)

private theorem ec12990_2713_1_941 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_414 ec12990_2713_1_552) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_732 e (ec12990_2713_1_877 e ec_h0)

private theorem ec12990_2713_1_942 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) ec12990_2713_1_498 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_509 ec12990_2713_1_498) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_677 e ec12990_2713_1_509 ec12990_2713_1_498 Bool.false Bool.false (ec12990_2713_1_936 e)

private theorem ec12990_2713_1_943 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_513 ec12990_2713_1_475) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_773 e (ec12990_2713_1_856 e)

private theorem ec12990_2713_1_944 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) ec12990_2713_1_521 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_470 ec12990_2713_1_521) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_658 e ec12990_2713_1_470 ec12990_2713_1_521 Bool.true Bool.false (ec12990_2713_1_939 e ec_h0)

private theorem ec12990_2713_1_945 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.mul (Nat.succ (nat_lit 6553599)) ec12990_2713_1_508) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_684 e ec12990_2713_1_508 Bool.false (nat_lit 6553599) (ec12990_2713_1_938 e)

private theorem ec12990_2713_1_946 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) ec12990_2713_1_590 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_571 ec12990_2713_1_590) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_617 e ec12990_2713_1_571 ec12990_2713_1_590 Bool.false Bool.true (ec12990_2713_1_941 e ec_h0)

private theorem ec12990_2713_1_947 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) ec12990_2713_1_558 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_562 ec12990_2713_1_558) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_658 e ec12990_2713_1_562 ec12990_2713_1_558 Bool.false Bool.false (ec12990_2713_1_943 e)

private theorem ec12990_2713_1_948 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) ec12990_2713_1_492 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_512 ec12990_2713_1_492) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_677 e ec12990_2713_1_512 ec12990_2713_1_492 Bool.false Bool.false (ec12990_2713_1_945 e)

private theorem ec12990_2713_1_949 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec12990_2713_1_75 (ec12990_2713_1_179 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_300 ec12990_2713_1_406) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_919 e (ec12990_2713_1_670 e ec12990_2713_1_232 (ec12990_2713_1_179 e) (ec12990_2713_1_646 e) (ec12990_2713_1_710 e))

private theorem ec12990_2713_1_950 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_463 ec12990_2713_1_511) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_900 e (ec12990_2713_1_735 e ec_h0)

private theorem ec12990_2713_1_951 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec12990_2713_1_69 (ec12990_2713_1_43 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_319 ec12990_2713_1_398) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_898 e (ec12990_2713_1_744 e)

private theorem ec12990_2713_1_952 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_319 ec12990_2713_1_398) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_951 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec12990_2713_1_45 (ec12990_2713_1_20 e) (ec12990_2713_1_27 e ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec12990_2713_1_953 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_203 e) (ec12990_2713_1_43 e))) (Nat.add ec12990_2713_1_301 ec12990_2713_1_399) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_907 e (ec12990_2713_1_746 e)

private theorem ec12990_2713_1_954 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.mul (Nat.succ (nat_lit 6553599)) ec12990_2713_1_488) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_684 e ec12990_2713_1_488 Bool.false (nat_lit 6553599) (ec12990_2713_1_952 e ec_h0)

private theorem ec12990_2713_1_955 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_2713_1_25 ec12990_2713_1_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_363 ec12990_2713_1_352) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_836 e (ec12990_2713_1_840 e)

private theorem ec12990_2713_1_956 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_363 ec12990_2713_1_352) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_955 e ec12990_2713_1_3

private theorem ec12990_2713_1_957 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) ec12990_2713_1_598 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_561 ec12990_2713_1_598) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_658 e ec12990_2713_1_561 ec12990_2713_1_598 Bool.false Bool.false (ec12990_2713_1_950 e ec_h0)

private theorem ec12990_2713_1_958 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.mul (Nat.succ (nat_lit 6553599)) ec12990_2713_1_494) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_684 e ec12990_2713_1_494 Bool.false (nat_lit 6553599) (ec12990_2713_1_956 e)

private theorem ec12990_2713_1_959 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (ec12990_2713_1_251 e) ec12990_2713_1_418 → @Eq Real (ec12990_2713_1_251 e) (ec12990_2713_1_229 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_483 ec12990_2713_1_418) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_681 e (ec12990_2713_1_229 e) (ec12990_2713_1_251 e) ec12990_2713_1_483 ec12990_2713_1_418 (ec12990_2713_1_953 e)

private theorem ec12990_2713_1_960 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_2713_1_24 ec12990_2713_1_170 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_373 ec12990_2713_1_334) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_812 e (ec12990_2713_1_868 e)

private theorem ec12990_2713_1_961 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_373 ec12990_2713_1_334) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_960 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec12990_2713_1_962 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) ec12990_2713_1_556 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_495 ec12990_2713_1_556) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_677 e ec12990_2713_1_495 ec12990_2713_1_556 Bool.false Bool.false (ec12990_2713_1_954 e ec_h0)

private theorem ec12990_2713_1_963 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_259 e) (ec12990_2713_1_246 e)) (Nat.add ec12990_2713_1_349 ec12990_2713_1_359) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_852 e (ec12990_2713_1_829 e)

private theorem ec12990_2713_1_964 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.mul (Nat.succ (nat_lit 13107199)) ec12990_2713_1_480) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_684 e ec12990_2713_1_480 Bool.false (nat_lit 13107199) (ec12990_2713_1_961 e)

private theorem ec12990_2713_1_965 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_417 e) ec12990_2713_1_72) (Nat.add ec12990_2713_1_393 ec12990_2713_1_302) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_777 e (ec12990_2713_1_909 e)

private theorem ec12990_2713_1_966 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_2713_1_251 e) (ec12990_2713_1_229 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_483 ec12990_2713_1_418) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_959 e (ec12990_2713_1_670 e ec12990_2713_1_268 (ec12990_2713_1_251 e) (ec12990_2713_1_667 e) (ec12990_2713_1_669 e))

private theorem ec12990_2713_1_967 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_483 ec12990_2713_1_418) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_966 e (ec12990_2713_1_532 e ec_h0)

private theorem ec12990_2713_1_968 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.mul (Nat.succ (nat_lit 6553599)) ec12990_2713_1_554) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_684 e ec12990_2713_1_554 Bool.false (nat_lit 6553599) (ec12990_2713_1_967 e ec_h0)

private theorem ec12990_2713_1_969 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_2713_1_423 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_260 e) ec12990_2713_1_188) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_318 ec12990_2713_1_434) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_778 e (ec12990_2713_1_927 e)

private theorem ec12990_2713_1_970 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_527 ec12990_2713_1_526) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_849 e (ec12990_2713_1_873 e)

private theorem ec12990_2713_1_971 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_440 ec12990_2713_1_510) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_940 e (ec12990_2713_1_756 e)

private theorem ec12990_2713_1_972 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) ec12990_2713_1_623 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_576 ec12990_2713_1_623) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_677 e ec12990_2713_1_576 ec12990_2713_1_623 Bool.false Bool.false (ec12990_2713_1_970 e)

private theorem ec12990_2713_1_973 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_2713_1_382 e) (ec12990_2713_1_423 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_330 ec12990_2713_1_340) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_889 e (ec12990_2713_1_855 e)

private theorem ec12990_2713_1_974 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_300 ec12990_2713_1_406) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_949 e (ec12990_2713_1_736 e ec_h0)

private theorem ec12990_2713_1_975 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_2713_1_382 e) (ec12990_2713_1_283 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_520 ec12990_2713_1_326) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_880 e (ec12990_2713_1_875 e)

private theorem ec12990_2713_1_976 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_520 ec12990_2713_1_326) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_975 e (ec12990_2713_1_592 e ec_h0)

private theorem ec12990_2713_1_977 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.mul (Nat.succ (nat_lit 6553599999)) ec12990_2713_1_493) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_684 e ec12990_2713_1_493 Bool.true (nat_lit 6553599999) (ec12990_2713_1_974 e ec_h0)

private theorem ec12990_2713_1_978 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_468 ec12990_2713_1_476) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_899 e (ec12990_2713_1_871 e)

private theorem ec12990_2713_1_979 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.mul (Nat.succ (nat_lit 6553599)) ec12990_2713_1_547) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_684 e ec12990_2713_1_547 Bool.false (nat_lit 6553599) (ec12990_2713_1_976 e ec_h0)

private theorem ec12990_2713_1_980 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) ec12990_2713_1_519 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_497 ec12990_2713_1_519) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_677 e ec12990_2713_1_497 ec12990_2713_1_519 Bool.true Bool.true (ec12990_2713_1_977 e ec_h0)

private theorem ec12990_2713_1_981 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) ec12990_2713_1_541 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_550 ec12990_2713_1_541) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_677 e ec12990_2713_1_550 ec12990_2713_1_541 Bool.false Bool.true (ec12990_2713_1_979 e ec_h0)

private theorem ec12990_2713_1_982 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec12990_2713_1_181 ec12990_2713_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_339 ec12990_2713_1_304) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_888 e (ec12990_2713_1_911 e)

private theorem ec12990_2713_1_983 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_339 ec12990_2713_1_304) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_982 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec12990_2713_1_984 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_2713_1_417 e) (ec12990_2713_1_408 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_386 ec12990_2713_1_482) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_779 e (ec12990_2713_1_963 e)

private theorem ec12990_2713_1_985 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_386 ec12990_2713_1_482) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_984 e (ec12990_2713_1_407 e)

private theorem ec12990_2713_1_986 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.mul (Nat.succ (nat_lit 131071)) ec12990_2713_1_446) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_684 e ec12990_2713_1_446 Bool.true (nat_lit 131071) (ec12990_2713_1_983 e)

private theorem ec12990_2713_1_987 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.mul (Nat.succ (nat_lit 199)) ec12990_2713_1_544) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_684 e ec12990_2713_1_544 Bool.false (nat_lit 199) (ec12990_2713_1_985 e)

private theorem ec12990_2713_1_988 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) ec12990_2713_1_566 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_546 ec12990_2713_1_566) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_677 e ec12990_2713_1_546 ec12990_2713_1_566 Bool.false Bool.false (ec12990_2713_1_987 e)

private theorem ec12990_2713_1_989 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_543 ec12990_2713_1_536) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_908 e ec_h0 (ec12990_2713_1_924 e ec_h0)

private theorem ec12990_2713_1_990 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_2713_1_423 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_417 e) ec12990_2713_1_72) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_350 ec12990_2713_1_478) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_878 e (ec12990_2713_1_965 e)

private theorem ec12990_2713_1_991 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_509 ec12990_2713_1_498) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_942 e (ec12990_2713_1_958 e)

private theorem ec12990_2713_1_992 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_512 ec12990_2713_1_492) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_948 e (ec12990_2713_1_964 e)

private theorem ec12990_2713_1_993 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) ec12990_2713_1_628 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_565 ec12990_2713_1_628) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_677 e ec12990_2713_1_565 ec12990_2713_1_628 Bool.false Bool.false (ec12990_2713_1_992 e)

private theorem ec12990_2713_1_994 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_335 ec12990_2713_1_458) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_920 e (ec12990_2713_1_986 e)

private theorem ec12990_2713_1_995 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_495 ec12990_2713_1_556) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_962 e ec_h0 (ec12990_2713_1_968 e ec_h0)

private theorem ec12990_2713_1_996 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_562 ec12990_2713_1_558) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_947 e (ec12990_2713_1_978 e)

private theorem ec12990_2713_1_997 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_561 ec12990_2713_1_598) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_957 e ec_h0 (ec12990_2713_1_989 e ec_h0)

private theorem ec12990_2713_1_998 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) ec12990_2713_1_631 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_647 e) (Nat.add ec12990_2713_1_635 ec12990_2713_1_631) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_658 e ec12990_2713_1_635 ec12990_2713_1_631 Bool.false Bool.true (ec12990_2713_1_997 e ec_h0)

private theorem ec12990_2713_1_999 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_529 ec12990_2713_1_591) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_825 e ec_h0 (ec12990_2713_1_995 e ec_h0)

private theorem ec12990_2713_1_1000 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_546 ec12990_2713_1_566) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_988 e (ec12990_2713_1_991 e)

private theorem ec12990_2713_1_1001 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_504 e ec_h0

private theorem ec12990_2713_1_1002 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_2713_1_244 e) (ec12990_2713_1_270 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_2713_1_244 e) (ec12990_2713_1_270 e)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) (Nat.add ec12990_2713_1_600 ec12990_2713_1_636) (ec12990_2713_1_617 e ec12990_2713_1_600 ec12990_2713_1_636 Bool.true Bool.true (ec12990_2713_1_617 e ec12990_2713_1_467 ec12990_2713_1_564 Bool.true Bool.true (ec12990_2713_1_617 e ec12990_2713_1_396 ec12990_2713_1_237 Bool.false Bool.true (ec12990_2713_1_614 e ec12990_2713_1_376 Bool.false (nat_lit 99) (ec12990_2713_1_747 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec12990_2713_1_259 e) (ec12990_2713_1_243 e) (@OAI.NumberTheory.Transcendence.Mobile.Layout.threshold_le e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e) (Nat.add ec12990_2713_1_104 ec12990_2713_1_161) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_259 e) (nat_lit 0) (ec12990_2713_1_50 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec12990_2713_1_437 e)) (ec12990_2713_1_435 e (nat_lit 1) (ec12990_2713_1_259 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec12990_2713_1_568 e)) (nat_lit 7) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_2713_1_437 e) ec12990_2713_1_104 ec12990_2713_1_161 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_2713_1_437 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_244 e) (nat_lit 0) ec12990_2713_1_85 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_2713_1_437 e)) (ec12990_2713_1_438 e ec12990_2713_1_10 (ec12990_2713_1_244 e) (ec12990_2713_1_292 e) (ec12990_2713_1_436 e)) (ec12990_2713_1_1001 e ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_2713_1_437 e) (ec12990_2713_1_244 e) (ec12990_2713_1_270 e) ec12990_2713_1_80 ec12990_2713_1_92 (ec12990_2713_1_435 e ec12990_2713_1_10 (ec12990_2713_1_244 e) (ec12990_2713_1_292 e) (ec12990_2713_1_436 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_2713_1_437 e) (ec12990_2713_1_259 e) ec12990_2713_1_66 (nat_lit 8) (ec12990_2713_1_438 e (nat_lit 1) (ec12990_2713_1_259 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec12990_2713_1_568 e))) h)))))) (ec12990_2713_1_614 e ec12990_2713_1_225 Bool.true (nat_lit 1807780919223536058367789) (ec12990_2713_1_619 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2713_1_45 (nat_lit 0) ec12990_2713_1_209 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_2713_1_609 e)) (ec12990_2713_1_711 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec12990_2713_1_915 e)) (ec12990_2713_1_946 e ec_h0 (ec12990_2713_1_789 e ec_h0 (ec12990_2713_1_850 e ec_h0 (ec12990_2713_1_614 e ec12990_2713_1_499 Bool.false (nat_lit 99) (ec12990_2713_1_748 e (ec12990_2713_1_34 (nat_lit 3) (ec12990_2713_1_244 e) (ec12990_2713_1_259 e) (ec12990_2713_1_1001 e ec_h0) h))))))) ((by decide +kernel))

private theorem ec12990_2713_1_1003 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → (@LT.lt Real Real.instLT (ec12990_2713_1_270 e) (ec12990_2713_1_244 e) → False) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec12990_2713_1_244 e) (ec12990_2713_1_270 e) (ec12990_2713_1_1002 e ec_h0)

private theorem ec12990_2713_1_1004 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_576 ec12990_2713_1_623) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_972 e (ec12990_2713_1_1000 e)

private theorem ec12990_2713_1_1005 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_565 ec12990_2713_1_628) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_993 e (ec12990_2713_1_999 e ec_h0)

private theorem ec12990_2713_1_1006 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) ec12990_2713_1_644 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_672 e) (Nat.add ec12990_2713_1_643 ec12990_2713_1_644) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_677 e ec12990_2713_1_643 ec12990_2713_1_644 Bool.false Bool.true (ec12990_2713_1_1005 e ec_h0)

private theorem ec12990_2713_1_1007 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec12990_2713_1_417 e) (ec12990_2713_1_372 e)) → @LT.lt Real Real.instLT (ec12990_2713_1_372 e) (ec12990_2713_1_417 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec12990_2713_1_417 e) (ec12990_2713_1_372 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec12990_2713_1_417 e) (ec12990_2713_1_372 e) h

private theorem ec12990_2713_1_1008 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec12990_2713_1_417 e) (ec12990_2713_1_372 e)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_374 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_417 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec12990_2713_1_417 e) (ec12990_2713_1_372 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec12990_2713_1_374 e) (ec12990_2713_1_417 e) (ec12990_2713_1_1007 e h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec12990_2713_1_30 (ec12990_2713_1_474 e) ec12990_2713_1_220 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_374 e) (nat_lit 0) ec12990_2713_1_96 (ec12990_2713_1_491 e) (ec12990_2713_1_596 e) (nat_lit 3) ((by decide +kernel)) (ec12990_2713_1_525 e Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_2713_1_485 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_244 e) (nat_lit 0) ec12990_2713_1_56 (ec12990_2713_1_489 e) (ec12990_2713_1_629 e) (ec12990_2713_1_504 e ec_h0)) (ec12990_2713_1_690 e)))

private theorem ec12990_2713_1_1009 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec12990_2713_1_417 e) (ec12990_2713_1_372 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_417 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec12990_2713_1_417 e) (ec12990_2713_1_372 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_374 e) (ec12990_2713_1_417 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec12990_2713_1_30 (ec12990_2713_1_474 e) ec12990_2713_1_220 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_374 e) (nat_lit 0) ec12990_2713_1_96 (ec12990_2713_1_491 e) (ec12990_2713_1_596 e) (nat_lit 3) ((by decide +kernel)) Bool.false (ec12990_2713_1_525 e Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_2713_1_485 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_244 e) (nat_lit 0) ec12990_2713_1_56 (ec12990_2713_1_489 e) (ec12990_2713_1_629 e) ((ec12990_2713_1_227 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec12990_2713_1_49 e) ec12990_2713_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_20 e) (ec12990_2713_1_141 e ec_h0)))) (ec12990_2713_1_690 e))) (ec12990_2713_1_1007 e h)

private theorem ec12990_2713_1_1010 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec12990_2713_1_417 e) (ec12990_2713_1_372 e)) → @LT.lt Real Real.instLT (ec12990_2713_1_372 e) (ec12990_2713_1_417 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec12990_2713_1_417 e) (ec12990_2713_1_372 e))) ↦ ec12990_2713_1_1007 e h

private theorem ec12990_2713_1_1011 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec12990_2713_1_417 e) (ec12990_2713_1_372 e)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_374 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_417 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec12990_2713_1_417 e) (ec12990_2713_1_372 e))) ↦ ec12990_2713_1_1008 e ec_h0 h

private theorem ec12990_2713_1_1012 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec12990_2713_1_417 e) (ec12990_2713_1_372 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_417 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec12990_2713_1_417 e) (ec12990_2713_1_372 e))) ↦ ec12990_2713_1_1009 e ec_h0 h

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma ideal_obstruction_oai
    (hx : Lattice e.ℓ X) (hr : v.Realizes (w.P false) M X e.s)
    (ht : e.keep ⊆ T)
    (hd : CloseDown G 0 0 (e.goodPrec/4) ((v.ideal f M).full * mask T)) : False := by
  obtain ⟨pick,hp⟩ := hr.sends (f := f) ht
  refine demo_obstruction hx hp (hd.wear (Paths.output_tame f.valid)
    (Paths.encoder_tame f.valid).inv (by positivity) ?_)
  have hc : 5 * (e.s:ℝ) ≤ e.cap := by linarith [e.ell_le_cap, e.s_le_ell]
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec12990_2713_1_417 e) (ec12990_2713_1_372 e)) fun (h : Not (@LE.le Real Real.instLE (ec12990_2713_1_417 e) (ec12990_2713_1_372 e))) ↦ ec12990_2713_1_1003 e ec_h0 fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec12990_2713_1_270 e) (ec12990_2713_1_244 e)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 7304910653188982441134000) ec12990_2713_1_238 (ec12990_2713_1_642 e) (Nat.add ec12990_2713_1_663 ec12990_2713_1_687) (ec12990_2713_1_658 e ec12990_2713_1_663 ec12990_2713_1_687 Bool.true Bool.true (ec12990_2713_1_658 e ec12990_2713_1_602 ec12990_2713_1_627 Bool.true Bool.false (ec12990_2713_1_658 e ec12990_2713_1_522 ec12990_2713_1_559 Bool.true Bool.true (ec12990_2713_1_658 e ec12990_2713_1_459 ec12990_2713_1_281 Bool.false Bool.true (ec12990_2713_1_657 e ec12990_2713_1_448 Bool.false (nat_lit 99) (ec12990_2713_1_879 e (ec12990_2713_1_34 (nat_lit 0) (ec12990_2713_1_246 e) (ec12990_2713_1_241 e) (ec12990_2713_1_859 e (ec12990_2713_1_677 e ec12990_2713_1_685 ec12990_2713_1_691 Bool.true Bool.true (ec12990_2713_1_677 e ec12990_2713_1_597 ec12990_2713_1_645 Bool.true Bool.false (ec12990_2713_1_677 e ec12990_2713_1_545 ec12990_2713_1_530 Bool.true Bool.true (ec12990_2713_1_677 e ec12990_2713_1_518 ec12990_2713_1_325 Bool.true Bool.true (ec12990_2713_1_684 e ec12990_2713_1_515 Bool.true (nat_lit 99) (ec12990_2713_1_913 e (ec12990_2713_1_1010 e h))) (ec12990_2713_1_923 e)) (ec12990_2713_1_994 e)) (ec12990_2713_1_1004 e)) (ec12990_2713_1_1006 e ec_h0 (ec12990_2713_1_677 e ec12990_2713_1_603 ec12990_2713_1_604 Bool.true Bool.true (ec12990_2713_1_981 e ec_h0 (ec12990_2713_1_684 e ec12990_2713_1_538 Bool.true (nat_lit 99) (ec12990_2713_1_990 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec12990_2713_1_417 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_417 e) (ec12990_2713_1_1012 e ec_h0 h)))))) (ec12990_2713_1_677 e ec12990_2713_1_471 ec12990_2713_1_569 Bool.true Bool.true (ec12990_2713_1_684 e ec12990_2713_1_465 Bool.true (nat_lit 6553599) (ec12990_2713_1_973 e (ec12990_2713_1_1011 e ec_h0 h))) (ec12990_2713_1_980 e ec_h0 (ec12990_2713_1_684 e ec12990_2713_1_516 Bool.true (nat_lit 24) (ec12990_2713_1_922 e h_1)))))))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.dye_le e ec_h0 (ec12990_2713_1_236 e) hc)))) (ec12990_2713_1_837 e)) (ec12990_2713_1_971 e)) (ec12990_2713_1_996 e)) (ec12990_2713_1_998 e ec_h0 (ec12990_2713_1_658 e ec12990_2713_1_567 ec12990_2713_1_563 Bool.true Bool.true (ec12990_2713_1_929 e ec_h0 (ec12990_2713_1_657 e ec12990_2713_1_442 Bool.true (nat_lit 99) (ec12990_2713_1_914 e (ec12990_2713_1_1011 e ec_h0 h)))) (ec12990_2713_1_944 e ec_h0 (ec12990_2713_1_657 e ec12990_2713_1_517 Bool.false (nat_lit 99) (ec12990_2713_1_969 e (ec12990_2713_1_34 (nat_lit 1) (ec12990_2713_1_417 e) (ec12990_2713_1_246 e) (ec12990_2713_1_1012 e ec_h0 h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 116) ec12990_2713_1_114 (ec12990_2713_1_574 e) (Nat.add ec12990_2713_1_431 ec12990_2713_1_443) (ec12990_2713_1_417 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_2713_1_246 e)) ec12990_2713_1_172 (Nat.mul (nat_lit 2) ec12990_2713_1_133) (ec12990_2713_1_666 e) (ec12990_2713_1_584 e (ec12990_2713_1_246 e) ec12990_2713_1_133 (nat_lit 2) (ec12990_2713_1_581 e ec12990_2713_1_13 (ec12990_2713_1_246 e) (ec12990_2713_1_293 e) (ec12990_2713_1_692 e))) (nat_lit 3) ((by decide +kernel)) Bool.true (ec12990_2713_1_583 e ec12990_2713_1_431 ec12990_2713_1_443 Bool.true Bool.true (ec12990_2713_1_583 e ec12990_2713_1_308 ec12990_2713_1_280 Bool.true Bool.false (ec12990_2713_1_585 e ec12990_2713_1_295 Bool.true (nat_lit 3) (ec12990_2713_1_586 e (ec12990_2713_1_374 e) (ec12990_2713_1_417 e) ec12990_2713_1_165 ec12990_2713_1_172 (ec12990_2713_1_581 e ec12990_2713_1_62 (ec12990_2713_1_374 e) (ec12990_2713_1_500 e) (ec12990_2713_1_665 e)) (ec12990_2713_1_666 e) (ec12990_2713_1_1010 e h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_2713_1_578 e) (ec12990_2713_1_244 e) (ec12990_2713_1_381 e) ec12990_2713_1_153 ec12990_2713_1_173 (ec12990_2713_1_581 e ec12990_2713_1_32 (ec12990_2713_1_244 e) (ec12990_2713_1_425 e) (ec12990_2713_1_689 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_2713_1_578 e) (ec12990_2713_1_374 e) ec12990_2713_1_163 (nat_lit 4) (ec12990_2713_1_582 e ec12990_2713_1_62 (ec12990_2713_1_374 e) (ec12990_2713_1_500 e) (ec12990_2713_1_665 e))) (ec12990_2713_1_548 e))) (ec12990_2713_1_583 e ec12990_2713_1_351 ec12990_2713_1_245 Bool.false Bool.true (ec12990_2713_1_585 e ec12990_2713_1_341 Bool.false (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec12990_2713_1_578 e) (ec12990_2713_1_417 e) (ec12990_2713_1_408 e) ec12990_2713_1_176 ec12990_2713_1_218 (ec12990_2713_1_581 e ec12990_2713_1_82 (ec12990_2713_1_417 e) (ec12990_2713_1_555 e) (ec12990_2713_1_579 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec12990_2713_1_578 e) (ec12990_2713_1_259 e) (ec12990_2713_1_246 e) ec12990_2713_1_127 ec12990_2713_1_135 (ec12990_2713_1_582 e (nat_lit 1) (ec12990_2713_1_259 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 116)) (ec12990_2713_1_695 e)) (ec12990_2713_1_582 e ec12990_2713_1_13 (ec12990_2713_1_246 e) (ec12990_2713_1_293 e) (ec12990_2713_1_692 e))) (ec12990_2713_1_407 e))) (ec12990_2713_1_586 e (ec12990_2713_1_270 e) (ec12990_2713_1_244 e) ec12990_2713_1_139 ec12990_2713_1_148 (ec12990_2713_1_584 e (ec12990_2713_1_259 e) ec12990_2713_1_120 (nat_lit 8) (ec12990_2713_1_581 e (nat_lit 1) (ec12990_2713_1_259 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 116)) (ec12990_2713_1_695 e))) (ec12990_2713_1_582 e ec12990_2713_1_32 (ec12990_2713_1_244 e) (ec12990_2713_1_425 e) (ec12990_2713_1_689 e)) h_1))))))))))) ((by decide +kernel))))

end Demo

/-! ## Amplification -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ideal_obstruction_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ideal_obstruction_oai
