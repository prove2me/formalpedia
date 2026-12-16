-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.basic_bounds_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T17:10:20.912991+00:00
-- url     : https://prove2.me/submissions/769ef406-b132-44c3-b776-3f1aa3aa09ee

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Order.WithTop
import Definitions.hex_ca.hex_60.Def_OAIQ846ER043

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Params
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameters for the clock construction

Finite quantitative estimates are collected separately from checking them under asymptotic
hypotheses. `Params` contains the inputs to these estimates. In addition to parameters from
the paper (`q` prime, `m` multiplicity, `M` a bound for Seed geometry) it includes a convenient
slack parameter `B`: this can be taken polylogarithmic in `m`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

namespace Params

variable (p : Params)

/-- Shorthand to pass all lower bounds to `scl`. -/
theorem lower :
    1000000 ≤ p.q ∧ p.q ≤ p.B ∧ p.B ^ 500 ≤ p.m ∧ 1000 * (p.q : ℝ) ≤ p.M :=
  ⟨p.q_lower, p.B_lower, p.m_lower, p.M_lower⟩

end Params

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

section Natural
variable (m n : ℕ)

theorem nat_pow : ((m ^ n : ℕ):ℝ) = (m : ℝ) ^ n := Nat.cast_pow ..
end Natural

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

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem realNLt (a b : ℝ) (h : ¬a < b) : b ≤ a := le_of_not_gt h
theorem natNLt (a b : ℕ) (h : ¬a < b) : (b : ℝ) ≤ a := natLe b a (le_of_not_gt h)

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Bits_Result
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low signals shared by the jobs

This is the bit decomposition, padding tensor extension and preparation of low
signals (including price and budget), as in the ERH manuscript. See also
`Statement`, `Expansion`, `Chunks` in this directory.

Our variant begins with the entries **already** localized; it is the seed
provider who has split at sector walls. Thus we arrange the wall here as a
pure overlap bound: regardless of momentum, at most two entries can have
small support in that direction.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open NumberField Filter OAI.NumberTheory.Transcendence.Tensor Primes
open scoped Classical

namespace Bits.Build

/-! ### Angular budget -/

private theorem ec8799_2327_1_277 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_122 (ec8799_2327_1_276 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)

private theorem ec8799_2327_1_278 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)

private theorem ec8799_2327_1_280 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)

private theorem ec8799_2327_1_281 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)

private theorem ec8799_2327_1_282 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_2327_1_279 p)

private theorem ec8799_2327_1_285 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_2327_1_279 p)

private theorem ec8799_2327_1_288 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_2327_1_279 p)

private theorem ec8799_2327_1_289 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_2327_1_279 p)

private theorem ec8799_2327_1_290 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec8799_2327_1_279 p)

private theorem ec8799_2327_1_292 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_14) ec8799_2327_1_130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec8799_2327_1_14)) (Nat.mul n ec8799_2327_1_130) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_285 p ec8799_2327_1_14 ec8799_2327_1_130

private theorem ec8799_2327_1_294 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_12) ec8799_2327_1_184 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec8799_2327_1_12)) (Nat.mul n ec8799_2327_1_184) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_285 p ec8799_2327_1_12 ec8799_2327_1_184

private theorem ec8799_2327_1_299 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_121 (ec8799_2327_1_275 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_121 ec8799_2327_1_11 (ec8799_2327_1_275 p) (ec8799_2327_1_277 p)

private theorem ec8799_2327_1_300 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_120 (ec8799_2327_1_274 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_120 ec8799_2327_1_12 (ec8799_2327_1_274 p) (ec8799_2327_1_299 p)

private theorem ec8799_2327_1_301 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_120) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_120 ec8799_2327_1_12 (ec8799_2327_1_274 p) (ec8799_2327_1_299 p)

private theorem ec8799_2327_1_303 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_118 (ec8799_2327_1_273 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_118 ec8799_2327_1_17 (ec8799_2327_1_273 p) (ec8799_2327_1_300 p)

private theorem ec8799_2327_1_304 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_115 (ec8799_2327_1_269 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_115 ec8799_2327_1_15 (ec8799_2327_1_269 p) (ec8799_2327_1_303 p)

private theorem ec8799_2327_1_305 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_111 (ec8799_2327_1_266 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_111 (ec8799_2327_1_160 p) (ec8799_2327_1_266 p) (ec8799_2327_1_304 p)

private theorem ec8799_2327_1_306 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_102 (ec8799_2327_1_263 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_102 (ec8799_2327_1_114 p) (ec8799_2327_1_263 p) (ec8799_2327_1_305 p)

private theorem ec8799_2327_1_310 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_101 (ec8799_2327_1_262 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_101 (ec8799_2327_1_94 p) (ec8799_2327_1_262 p) (ec8799_2327_1_306 p)

private theorem ec8799_2327_1_314 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_99 (ec8799_2327_1_260 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_99 (ec8799_2327_1_39 p) (ec8799_2327_1_260 p) (ec8799_2327_1_310 p)

private theorem ec8799_2327_1_319 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_93 (ec8799_2327_1_255 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_93 ec8799_2327_1_65 (ec8799_2327_1_255 p) (ec8799_2327_1_314 p)

private theorem ec8799_2327_1_322 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_89 (ec8799_2327_1_253 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_89 (ec8799_2327_1_117 p) (ec8799_2327_1_253 p) (ec8799_2327_1_319 p)

private theorem ec8799_2327_1_328 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_87 (ec8799_2327_1_247 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_87 (ec8799_2327_1_13 p) (ec8799_2327_1_247 p) (ec8799_2327_1_322 p)

private theorem ec8799_2327_1_329 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec8799_2327_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_2327_1_31 ec8799_2327_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_234 ec8799_2327_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_282 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_2327_1_31 ec8799_2327_1_11) ec8799_2327_1_15 ec8799_2327_1_234 ec8799_2327_1_180 (ec8799_2327_1_290 p ec8799_2327_1_31 ec8799_2327_1_11 ec8799_2327_1_188 ec8799_2327_1_187 (ec8799_2327_1_294 p (nat_lit 6) (ec8799_2327_1_301 p)) (ec8799_2327_1_280 p ec8799_2327_1_121 ec8799_2327_1_11 (ec8799_2327_1_275 p) (ec8799_2327_1_277 p))) (ec8799_2327_1_278 p ec8799_2327_1_115 ec8799_2327_1_15 (ec8799_2327_1_269 p) (ec8799_2327_1_303 p))

private theorem ec8799_2327_1_330 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_234 ec8799_2327_1_180) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_329 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec8799_2327_1_332 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_80 (ec8799_2327_1_239 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_80 (ec8799_2327_1_42 p) (ec8799_2327_1_239 p) (ec8799_2327_1_328 p)

private theorem ec8799_2327_1_336 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_76 (ec8799_2327_1_235 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_76 (ec8799_2327_1_46 p) (ec8799_2327_1_235 p) (ec8799_2327_1_332 p)

private theorem ec8799_2327_1_340 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_74 (ec8799_2327_1_225 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_74 (ec8799_2327_1_96 p) (ec8799_2327_1_225 p) (ec8799_2327_1_336 p)

private theorem ec8799_2327_1_349 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_67 (ec8799_2327_1_201 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_67 (ec8799_2327_1_79 p) (ec8799_2327_1_201 p) (ec8799_2327_1_340 p)

private theorem ec8799_2327_1_355 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_63 ec8799_2327_1_162 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_63 (ec8799_2327_1_116 p) ec8799_2327_1_162 (ec8799_2327_1_349 p)

private theorem ec8799_2327_1_360 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p) ec8799_2327_1_40 ec8799_2327_1_112 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_281 p ec8799_2327_1_40 ec8799_2327_1_90 ec8799_2327_1_112 (ec8799_2327_1_355 p)

private theorem ec8799_2327_1_361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_40) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_40 ec8799_2327_1_90 ec8799_2327_1_112 (ec8799_2327_1_355 p)

private theorem ec8799_2327_1_364 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) ec8799_2327_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122 ec8799_2327_1_19) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_278 p ec8799_2327_1_19 ec8799_2327_1_14 ec8799_2327_1_88 (ec8799_2327_1_360 p)

private theorem ec8799_2327_1_366 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_2327_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122 ec8799_2327_1_19) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_280 p ec8799_2327_1_19 ec8799_2327_1_14 ec8799_2327_1_88 (ec8799_2327_1_360 p)

private theorem ec8799_2327_1_368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_2327_1_90)) (Nat.mul (nat_lit 594) ec8799_2327_1_135) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_285 p ec8799_2327_1_90 ec8799_2327_1_135 (nat_lit 594) (ec8799_2327_1_361 p)

private theorem ec8799_2327_1_373 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_2327_1_14)) (Nat.mul (nat_lit 6) ec8799_2327_1_130) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_292 p (nat_lit 6) (ec8799_2327_1_366 p)

private theorem ec8799_2327_1_375 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2327_1_14) (Nat.mul (nat_lit 256) ec8799_2327_1_131) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_289 p ec8799_2327_1_14 ec8799_2327_1_131 (nat_lit 256) (ec8799_2327_1_364 p)

private theorem ec8799_2327_1_376 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2327_1_14) ec8799_2327_1_137 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_2327_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2327_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_141 ec8799_2327_1_137) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_288 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_2327_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2327_1_14) ec8799_2327_1_141 ec8799_2327_1_137 (ec8799_2327_1_368 p)

private theorem ec8799_2327_1_382 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_2327_1_279 p) ec8799_2327_1_11 ec8799_2327_1_185 → @Eq Real ec8799_2327_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_2327_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_134 ec8799_2327_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_282 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_2327_1_14) ec8799_2327_1_11 ec8799_2327_1_134 ec8799_2327_1_185 (ec8799_2327_1_373 p)

private theorem ec8799_2327_1_390 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec8799_2327_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_2327_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_134 ec8799_2327_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_382 p (ec8799_2327_1_278 p ec8799_2327_1_121 ec8799_2327_1_11 (ec8799_2327_1_275 p) (ec8799_2327_1_277 p))

private theorem ec8799_2327_1_391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_134 ec8799_2327_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_390 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))

private theorem ec8799_2327_1_435 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_2327_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2327_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_141 ec8799_2327_1_137) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_376 p (ec8799_2327_1_375 p)

private theorem ec8799_2327_1_436 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_2327_1_279 p) (Nat.add ec8799_2327_1_141 ec8799_2327_1_137) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_435 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

/-! ### Pad tensor -/

variable {K : Type} [Field K] [NumberField K]

/-! ### Width-cost estimates -/

variable {p : Params} {Q : DigitPrime K}

private theorem ec8799_6142_1_6 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) n) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

private theorem ec8799_6142_1_14 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2

private theorem ec8799_6142_1_29 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec8799_6142_1_20), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec8799_6142_1_20 s ec8799_6142_1_20 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4) ec8799_6142_1_20

private theorem ec8799_6142_1_30 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec8799_6142_1_20) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec8799_6142_1_20 slots) k Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4) ec8799_6142_1_20 k) Bool.true → False :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4) ec8799_6142_1_20

private theorem ec8799_6142_1_35 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec8799_6142_1_20) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec8799_6142_1_20 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec8799_6142_1_20 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_6142_1_20 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4) ec8799_6142_1_20

private theorem ec8799_6142_1_44 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec8799_6142_1_20) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec8799_6142_1_20 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec8799_6142_1_20 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_6142_1_20 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4) ec8799_6142_1_20

private theorem ec8799_6142_1_50 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c_pos K ec_h0 ec_h1 Q

private theorem ec8799_6142_1_63 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_6142_1_46 p) n)) (@LT.lt Real Real.instLT (ec8799_6142_1_46 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_6142_1_46 p) n)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec8799_6142_1_46 p)

private theorem ec8799_6142_1_64 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec8799_6142_1_51) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec8799_6142_1_51 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec8799_6142_1_51

private theorem ec8799_6142_1_65 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec8799_6142_1_48 K ec_h0 ec_h1 Q)

private theorem ec8799_6142_1_70 :
    ∀ (b : Real), Not (@LT.lt Real Real.instLT ec8799_6142_1_67 b) → @LE.le Real Real.instLE b ec8799_6142_1_67 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt ec8799_6142_1_67

private theorem ec8799_6142_1_82 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_46 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_6142_1_46 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_46 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_6142_1_46 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_6142_1_46 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_6142_1_46 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_46 p) → @LE.le Real Real.instLE (ec8799_6142_1_46 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_6142_1_46 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec8799_6142_1_46 p)

private theorem ec8799_6142_1_90 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))

private theorem ec8799_6142_1_94 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec8799_6142_1_55)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ec8799_6142_1_55) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_6 p ec8799_6142_1_55

private theorem ec8799_6142_1_115 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec8799_6142_1_51) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec8799_6142_1_51 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec8799_6142_1_128 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec8799_6142_1_134 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec8799_6142_1_152 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_46 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_6142_1_46 p) ec8799_6142_1_28)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_6142_1_46 p) ec8799_6142_1_28)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec8799_6142_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_6142_1_46 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_46 p) → @LE.le Real Real.instLE (ec8799_6142_1_46 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_6142_1_46 p) ec8799_6142_1_28) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec8799_6142_1_82 p ec8799_6142_1_28 ((by decide +kernel))).2

private theorem ec8799_6142_1_153 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_46 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_6142_1_46 p) ec8799_6142_1_33)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_6142_1_46 p) ec8799_6142_1_33)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec8799_6142_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_6142_1_46 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_46 p) → @LE.le Real Real.instLE (ec8799_6142_1_46 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_6142_1_46 p) ec8799_6142_1_33) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec8799_6142_1_82 p ec8799_6142_1_33 ((by decide +kernel))).2

private theorem ec8799_6142_1_154 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_46 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_6142_1_46 p) ec8799_6142_1_55)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_6142_1_46 p) ec8799_6142_1_55)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec8799_6142_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_6142_1_46 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_46 p) → @LE.le Real Real.instLE (ec8799_6142_1_46 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_6142_1_46 p) ec8799_6142_1_55) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec8799_6142_1_82 p ec8799_6142_1_55 ((by decide +kernel))).2

private theorem ec8799_6142_1_155 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_6142_1_46 p) ec8799_6142_1_33)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec8799_6142_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_6142_1_46 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec8799_6142_1_153 p).2.1

private theorem ec8799_6142_1_156 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_6142_1_46 p) ec8799_6142_1_55)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec8799_6142_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_6142_1_46 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec8799_6142_1_154 p).2.1

private theorem ec8799_6142_1_165 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_6142_1_48 K ec_h0 ec_h1 Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_6142_1_46 p)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_46 p) hq.2 (ec8799_6142_1_50 K ec_h0 ec_h1 Q)

private theorem ec8799_6142_1_166 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_46 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_46 p) (ec8799_6142_1_50 K ec_h0 ec_h1 Q) hq.2

private theorem ec8799_6142_1_168 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec8799_6142_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec8799_6142_1_93 Bool.false (nat_lit 1000000) (nat_lit 1) ec8799_6142_1_64

private theorem ec8799_6142_1_179 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (b : Nat), @LE.le Nat instLENat (ec8799_6142_1_177 p) b → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec8799_6142_1_177 p)) (@Nat.cast Real Real.instNatCast b) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec8799_6142_1_177 p)

private theorem ec8799_6142_1_198 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec8799_6142_1_193 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_193 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec8799_6142_1_193 p)

private theorem ec8799_6142_1_224 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec8799_6142_1_187 p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec8799_6142_1_187 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec8799_6142_1_187 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec8799_6142_1_187 p)

private theorem ec8799_6142_1_235 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_189 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_189 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) → @LT.lt Real Real.instLT (ec8799_6142_1_189 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_189 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_189 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_189 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec8799_6142_1_189 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_189 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_189 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_189 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) → @LE.le Real Real.instLE (ec8799_6142_1_189 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_189 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_189 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_189 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_6142_1_189 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_189 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) → @LE.le Real Real.instLE (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_189 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_189 p) → @LE.le Real Real.instLE (ec8799_6142_1_189 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_189 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_189 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_189 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_6142_1_48 K ec_h0 ec_h1 Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_6142_1_189 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_189 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_189 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_6142_1_48 K ec_h0 ec_h1 Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_6142_1_189 p)))))))))))))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_189 p)

private theorem ec8799_6142_1_240 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_6142_1_39 ec8799_6142_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec8799_6142_1_39 ec8799_6142_1_203) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_6142_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec8799_6142_1_39 ec8799_6142_1_203

private theorem ec8799_6142_1_241 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_193 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_193 p) (ec8799_6142_1_48 K ec_h0 ec_h1 Q))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_193 p) → @LE.le Real Real.instLE (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_193 p) (ec8799_6142_1_48 K ec_h0 ec_h1 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_6142_1_193 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_193 p) (ec8799_6142_1_48 K ec_h0 ec_h1 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec8799_6142_1_193 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_193 p) (ec8799_6142_1_48 K ec_h0 ec_h1 Q))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_193 p) → @LE.le Real Real.instLE (ec8799_6142_1_193 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_193 p) (ec8799_6142_1_48 K ec_h0 ec_h1 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) → @LE.le Real Real.instLE (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_193 p) (ec8799_6142_1_48 K ec_h0 ec_h1 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_193 p) (ec8799_6142_1_48 K ec_h0 ec_h1 Q)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_193 p) (ec8799_6142_1_48 K ec_h0 ec_h1 Q))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_6142_1_193 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_6142_1_48 K ec_h0 ec_h1 Q)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_193 p) (ec8799_6142_1_48 K ec_h0 ec_h1 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec8799_6142_1_193 p) (ec8799_6142_1_48 K ec_h0 ec_h1 Q))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_6142_1_193 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_6142_1_48 K ec_h0 ec_h1 Q)))))))))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec8799_6142_1_193 p) (ec8799_6142_1_48 K ec_h0 ec_h1 Q)).2.2.2.2

private theorem ec8799_6142_1_243 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_6142_1_39 ec8799_6142_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec8799_6142_1_39 ec8799_6142_1_203) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_6142_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec8799_6142_1_39 ec8799_6142_1_203

private theorem ec8799_6142_1_245 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_6142_1_39 ec8799_6142_1_203 ec8799_6142_1_39 ec8799_6142_1_203 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec8799_6142_1_39 ec8799_6142_1_203

private theorem ec8799_6142_1_253 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec8799_6142_1_180) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec8799_6142_1_62)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec8799_6142_1_180 ec8799_6142_1_62 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec8799_6142_1_254 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec8799_6142_1_20 (ec8799_6142_1_216 p) ec8799_6142_1_20 (ec8799_6142_1_216 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_29 (ec8799_6142_1_216 p)

private theorem ec8799_6142_1_256 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec8799_6142_1_20 (ec8799_6142_1_221 p) ec8799_6142_1_20 (ec8799_6142_1_221 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_29 (ec8799_6142_1_221 p)

private theorem ec8799_6142_1_269 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_6142_1_46 p) ec8799_6142_1_55) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ (ec8799_6142_1_154 p).1 (ec8799_6142_1_166 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_270 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_6142_1_46 p) ec8799_6142_1_33) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ (ec8799_6142_1_153 p).1 (ec8799_6142_1_166 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_271 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec8799_6142_1_46 p) ec8799_6142_1_40) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ (ec8799_6142_1_82 p ec8799_6142_1_40 ((by decide +kernel))).2.1 (ec8799_6142_1_166 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_329 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec8799_6142_1_20 (ec8799_6142_1_306 K ec_h0 ec_h1 p Q) ec8799_6142_1_20 (ec8799_6142_1_306 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_29 (ec8799_6142_1_306 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_331 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec8799_6142_1_54 (ec8799_6142_1_290 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec8799_6142_1_54 (ec8799_6142_1_290 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_6142_1_54 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec8799_6142_1_54 (ec8799_6142_1_290 p)

private theorem ec8799_6142_1_332 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec8799_6142_1_54 (ec8799_6142_1_290 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec8799_6142_1_54 (ec8799_6142_1_290 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_6142_1_54 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec8799_6142_1_54 (ec8799_6142_1_290 p)

private theorem ec8799_6142_1_334 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec8799_6142_1_54 (ec8799_6142_1_290 p) ec8799_6142_1_54 (ec8799_6142_1_290 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec8799_6142_1_54 (ec8799_6142_1_290 p)

private theorem ec8799_6142_1_339 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_330 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_330 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_6142_1_330 p)

private theorem ec8799_6142_1_342 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_330 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_330 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_330 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_6142_1_330 p)

private theorem ec8799_6142_1_368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec8799_6142_1_190 p) (ec8799_6142_1_192 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec8799_6142_1_192 p) (ec8799_6142_1_190 p) (ec8799_6142_1_6 p ec8799_6142_1_40)

private theorem ec8799_6142_1_370 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec8799_6142_1_37 (ec8799_6142_1_344 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec8799_6142_1_37 (ec8799_6142_1_344 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_6142_1_37 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4004) ec8799_6142_1_37 (ec8799_6142_1_344 p)

private theorem ec8799_6142_1_371 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec8799_6142_1_37 (ec8799_6142_1_344 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec8799_6142_1_37 (ec8799_6142_1_344 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_6142_1_37 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4004) ec8799_6142_1_37 (ec8799_6142_1_344 p)

private theorem ec8799_6142_1_374 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec8799_6142_1_37 (ec8799_6142_1_344 p) ec8799_6142_1_37 (ec8799_6142_1_344 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4004) ec8799_6142_1_37 (ec8799_6142_1_344 p)

private theorem ec8799_6142_1_380 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec8799_6142_1_191 p) (ec8799_6142_1_267 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_6142_1_191 p) (ec8799_6142_1_267 K ec_h0 ec_h1 p Q)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec8799_6142_1_191 p) (ec8799_6142_1_267 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_426 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec8799_6142_1_39 ec8799_6142_1_203 ec8799_6142_1_2 ec8799_6142_1_117 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec8799_6142_1_39 ec8799_6142_1_203 ec8799_6142_1_2 ec8799_6142_1_93 ec8799_6142_1_117 ec8799_6142_1_245

private theorem ec8799_6142_1_476 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec8799_6142_1_54 (ec8799_6142_1_290 p) ec8799_6142_1_7 (ec8799_6142_1_214 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec8799_6142_1_54 (ec8799_6142_1_290 p) ec8799_6142_1_7 (ec8799_6142_1_38 p) (ec8799_6142_1_214 p) (ec8799_6142_1_334 p)

private theorem ec8799_6142_1_485 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_487 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_6142_1_84 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_488 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_6142_1_84 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_490 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_491 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_486 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_6142_1_486 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_492 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_486 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_486 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_486 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_6142_1_486 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_494 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec8799_6142_1_37 (ec8799_6142_1_344 p) ec8799_6142_1_15 (ec8799_6142_1_113 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4004) ec8799_6142_1_37 (ec8799_6142_1_344 p) ec8799_6142_1_15 (ec8799_6142_1_250 p) (ec8799_6142_1_113 p) (ec8799_6142_1_374 p)

private theorem ec8799_6142_1_520 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_521 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_6142_1_118 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_523 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_6142_1_118 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_524 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_525 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_6142_1_522 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_526 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_6142_1_522 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_527 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_6142_1_522 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_528 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec8799_6142_1_522 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_529 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_6142_1_522 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_538 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11672240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11672240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11672240) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p)

private theorem ec8799_6142_1_540 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p) ec8799_6142_1_194 (ec8799_6142_1_536 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p)

private theorem ec8799_6142_1_541 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11672240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11672240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11672240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_6142_1_194 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p)

private theorem ec8799_6142_1_542 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11672240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11672240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11672240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_6142_1_194 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p)

private theorem ec8799_6142_1_543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_539 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_539 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_6142_1_539 p)

private theorem ec8799_6142_1_544 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_539 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_539 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_6142_1_539 p)

private theorem ec8799_6142_1_545 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_6142_1_539 p)

private theorem ec8799_6142_1_547 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_539 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_539 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_6142_1_539 p)

private theorem ec8799_6142_1_548 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_6142_1_539 p)

private theorem ec8799_6142_1_549 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_539 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_539 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_6142_1_539 p)

private theorem ec8799_6142_1_557 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_558 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132528) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132528) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132528) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_6142_1_215 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_560 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132528) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132528) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132528) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_6142_1_215 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_561 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132528) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132528) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132528) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_562 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_6142_1_559 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_563 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_6142_1_559 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_564 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec8799_6142_1_559 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_565 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_6142_1_559 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_566 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_6142_1_559 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_567 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_6142_1_559 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_568 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_6142_1_559 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_569 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_6142_1_559 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_574 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q) ec8799_6142_1_47 (ec8799_6142_1_395 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_490 K ec_h0 ec_h1 p Q ec8799_6142_1_47 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q) (ec8799_6142_1_395 K ec_h0 ec_h1 p Q) (ec8799_6142_1_485 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_576 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236976) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236976) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236976) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_6142_1_232 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_577 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236976) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236976) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236976) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q) d t :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_578 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_579 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236976) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236976) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236976) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_6142_1_232 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_580 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_6142_1_575 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_581 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec8799_6142_1_575 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_582 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_6142_1_575 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_583 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_6142_1_575 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_584 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_6142_1_575 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_585 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_6142_1_575 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_586 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec8799_6142_1_575 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_587 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add k l) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_6142_1_575 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_592 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q) ec8799_6142_1_18 (ec8799_6142_1_222 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_490 K ec_h0 ec_h1 p Q ec8799_6142_1_18 (ec8799_6142_1_267 K ec_h0 ec_h1 p Q) (ec8799_6142_1_222 p) (ec8799_6142_1_574 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_593 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q) ec8799_6142_1_106 (ec8799_6142_1_483 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_524 K ec_h0 ec_h1 p Q ec8799_6142_1_106 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q) (ec8799_6142_1_483 K ec_h0 ec_h1 p Q) (ec8799_6142_1_520 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_595 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p) ec8799_6142_1_186 (ec8799_6142_1_530 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_538 p ec8799_6142_1_186 ec8799_6142_1_23 (ec8799_6142_1_530 p) (ec8799_6142_1_540 p)

private theorem ec8799_6142_1_597 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_6142_1_93 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec8799_6142_1_39 ec8799_6142_1_203 (Nat.add ec8799_6142_1_127 ec8799_6142_1_171) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_6142_1_93 (nat_lit 0) (ec8799_6142_1_69 ec8799_6142_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec8799_6142_1_239) (ec8799_6142_1_240 ec8799_6142_1_2 ec8799_6142_1_93 ec8799_6142_1_117 ec8799_6142_1_245) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec8799_6142_1_239 ec8799_6142_1_127 ec8799_6142_1_171 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec8799_6142_1_239 ec8799_6142_1_102 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec8799_6142_1_239 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_6142_1_62 (nat_lit 0) ec8799_6142_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec8799_6142_1_239) (ec8799_6142_1_243 (nat_lit 1) ec8799_6142_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec8799_6142_1_426) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec8799_6142_1_239 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec8799_6142_1_62) ec8799_6142_1_93 ec8799_6142_1_98 ec8799_6142_1_112 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec8799_6142_1_239 ec8799_6142_1_62 ec8799_6142_1_78 (nat_lit 1000000) (ec8799_6142_1_240 (nat_lit 1) ec8799_6142_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec8799_6142_1_426)) (ec8799_6142_1_243 ec8799_6142_1_2 ec8799_6142_1_93 ec8799_6142_1_117 ec8799_6142_1_245) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec8799_6142_1_93 ec8799_6142_1_62 Bool.false (nat_lit 1000000) (nat_lit 0) ec8799_6142_1_64)))

private theorem ec8799_6142_1_598 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec8799_6142_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_6142_1_41 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec8799_6142_1_93 (ec8799_6142_1_41 p) (ec8799_6142_1_115 p) ec8799_6142_1_597

private theorem ec8799_6142_1_599 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_41 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_6142_1_93 (ec8799_6142_1_41 p) ec8799_6142_1_597 (ec8799_6142_1_115 p)

private theorem ec8799_6142_1_600 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_6142_1_41 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_6142_1_46 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec8799_6142_1_41 p) (ec8799_6142_1_46 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1) (ec8799_6142_1_599 p)

private theorem ec8799_6142_1_601 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_187 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_6142_1_118 ec8799_6142_1_79) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_521 K ec_h0 ec_h1 p Q ec8799_6142_1_79 (ec8799_6142_1_187 p) (ec8799_6142_1_468 K ec_h0 ec_h1 p Q) (ec8799_6142_1_593 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_602 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q) ec8799_6142_1_79 (ec8799_6142_1_468 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_524 K ec_h0 ec_h1 p Q ec8799_6142_1_79 (ec8799_6142_1_187 p) (ec8799_6142_1_468 K ec_h0 ec_h1 p Q) (ec8799_6142_1_593 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_603 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q) ec8799_6142_1_210 (ec8799_6142_1_550 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_561 K ec_h0 ec_h1 p Q ec8799_6142_1_210 (ec8799_6142_1_284 K ec_h0 ec_h1 p Q) (ec8799_6142_1_550 K ec_h0 ec_h1 p Q) (ec8799_6142_1_557 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_604 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q) ec8799_6142_1_219 (ec8799_6142_1_556 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_577 K ec_h0 ec_h1 p Q ec8799_6142_1_219 (ec8799_6142_1_85 p) (ec8799_6142_1_556 K ec_h0 ec_h1 p Q) (ec8799_6142_1_578 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_605 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p) ec8799_6142_1_172 (ec8799_6142_1_514 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_538 p ec8799_6142_1_172 ec8799_6142_1_24 (ec8799_6142_1_514 p) (ec8799_6142_1_595 p)

private theorem ec8799_6142_1_606 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q) ec8799_6142_1_34 (ec8799_6142_1_397 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_524 K ec_h0 ec_h1 p Q ec8799_6142_1_34 (ec8799_6142_1_266 K ec_h0 ec_h1 p Q) (ec8799_6142_1_397 K ec_h0 ec_h1 p Q) (ec8799_6142_1_602 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_607 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q) ec8799_6142_1_16 (ec8799_6142_1_220 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_524 K ec_h0 ec_h1 p Q ec8799_6142_1_16 (ec8799_6142_1_267 K ec_h0 ec_h1 p Q) (ec8799_6142_1_220 p) (ec8799_6142_1_606 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_608 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q) ec8799_6142_1_195 (ec8799_6142_1_532 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_561 K ec_h0 ec_h1 p Q ec8799_6142_1_195 (ec8799_6142_1_206 p) (ec8799_6142_1_532 K ec_h0 ec_h1 p Q) (ec8799_6142_1_603 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_609 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p) ec8799_6142_1_163 (ec8799_6142_1_507 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_538 p ec8799_6142_1_163 ec8799_6142_1_25 (ec8799_6142_1_507 p) (ec8799_6142_1_605 p)

private theorem ec8799_6142_1_610 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q) ec8799_6142_1_211 (ec8799_6142_1_553 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_577 K ec_h0 ec_h1 p Q ec8799_6142_1_211 ec8799_6142_1_114 (ec8799_6142_1_553 K ec_h0 ec_h1 p Q) (ec8799_6142_1_604 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_611 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p) ec8799_6142_1_145 (ec8799_6142_1_499 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_538 p ec8799_6142_1_145 ec8799_6142_1_27 (ec8799_6142_1_499 p) (ec8799_6142_1_609 p)

private theorem ec8799_6142_1_612 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q) ec8799_6142_1_182 (ec8799_6142_1_517 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_561 K ec_h0 ec_h1 p Q ec8799_6142_1_182 (ec8799_6142_1_74 K ec_h0 ec_h1 Q) (ec8799_6142_1_517 p) (ec8799_6142_1_608 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_613 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p) ec8799_6142_1_137 (ec8799_6142_1_478 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_538 p ec8799_6142_1_137 (ec8799_6142_1_201 p) (ec8799_6142_1_478 p) (ec8799_6142_1_611 p)

private theorem ec8799_6142_1_614 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q) ec8799_6142_1_196 (ec8799_6142_1_546 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_577 K ec_h0 ec_h1 p Q ec8799_6142_1_196 (ec8799_6142_1_206 p) (ec8799_6142_1_546 K ec_h0 ec_h1 p Q) (ec8799_6142_1_610 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_615 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_87 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_6142_1_215 ec8799_6142_1_175) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_558 K ec_h0 ec_h1 p Q ec8799_6142_1_175 (ec8799_6142_1_87 p) (ec8799_6142_1_506 p) (ec8799_6142_1_612 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_616 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q) ec8799_6142_1_175 (ec8799_6142_1_506 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_561 K ec_h0 ec_h1 p Q ec8799_6142_1_175 (ec8799_6142_1_87 p) (ec8799_6142_1_506 p) (ec8799_6142_1_612 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_617 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p) ec8799_6142_1_126 (ec8799_6142_1_439 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_538 p ec8799_6142_1_126 ec8799_6142_1_180 (ec8799_6142_1_439 p) (ec8799_6142_1_613 p)

private theorem ec8799_6142_1_618 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_6142_1_180) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_6142_1_194 ec8799_6142_1_126) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_541 p ec8799_6142_1_126 ec8799_6142_1_180 (ec8799_6142_1_439 p) (ec8799_6142_1_613 p)

private theorem ec8799_6142_1_619 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p)) ec8799_6142_1_180 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_6142_1_194 ec8799_6142_1_126) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_542 p ec8799_6142_1_126 ec8799_6142_1_180 (ec8799_6142_1_439 p) (ec8799_6142_1_613 p)

private theorem ec8799_6142_1_620 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p)) (ec8799_6142_1_87 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_6142_1_194 ec8799_6142_1_101) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_542 p ec8799_6142_1_101 (ec8799_6142_1_87 p) (ec8799_6142_1_409 p) (ec8799_6142_1_617 p)

private theorem ec8799_6142_1_621 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p) ec8799_6142_1_101 (ec8799_6142_1_409 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_538 p ec8799_6142_1_101 (ec8799_6142_1_87 p) (ec8799_6142_1_409 p) (ec8799_6142_1_617 p)

private theorem ec8799_6142_1_622 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q) ec8799_6142_1_162 (ec8799_6142_1_484 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_561 K ec_h0 ec_h1 p Q ec8799_6142_1_162 (ec8799_6142_1_205 p) (ec8799_6142_1_484 p) (ec8799_6142_1_616 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_623 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q) ec8799_6142_1_181 (ec8799_6142_1_535 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_577 K ec_h0 ec_h1 p Q ec8799_6142_1_181 (ec8799_6142_1_74 K ec_h0 ec_h1 Q) (ec8799_6142_1_535 K ec_h0 ec_h1 p Q) (ec8799_6142_1_614 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_624 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p) ec8799_6142_1_71 (ec8799_6142_1_309 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_538 p ec8799_6142_1_71 (ec8799_6142_1_205 p) (ec8799_6142_1_309 p) (ec8799_6142_1_621 p)

private theorem ec8799_6142_1_625 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q) ec8799_6142_1_150 (ec8799_6142_1_475 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_561 K ec_h0 ec_h1 p Q ec8799_6142_1_150 ec8799_6142_1_23 (ec8799_6142_1_475 p) (ec8799_6142_1_622 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_626 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p) ec8799_6142_1_53 ec8799_6142_1_213 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_538 p ec8799_6142_1_53 (ec8799_6142_1_85 p) ec8799_6142_1_213 (ec8799_6142_1_624 p)

private theorem ec8799_6142_1_627 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q) ec8799_6142_1_174 (ec8799_6142_1_515 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_577 K ec_h0 ec_h1 p Q ec8799_6142_1_174 (ec8799_6142_1_204 p) (ec8799_6142_1_515 K ec_h0 ec_h1 p Q) (ec8799_6142_1_623 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_628 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p) ec8799_6142_1_0 ec8799_6142_1_151 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_538 p ec8799_6142_1_0 ec8799_6142_1_62 ec8799_6142_1_151 (ec8799_6142_1_626 p)

private theorem ec8799_6142_1_629 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q) ec8799_6142_1_135 (ec8799_6142_1_458 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_561 K ec_h0 ec_h1 p Q ec8799_6142_1_135 ec8799_6142_1_24 (ec8799_6142_1_458 p) (ec8799_6142_1_625 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_630 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q) ec8799_6142_1_161 (ec8799_6142_1_497 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_577 K ec_h0 ec_h1 p Q ec8799_6142_1_161 (ec8799_6142_1_285 K ec_h0 ec_h1 p Q) (ec8799_6142_1_497 p) (ec8799_6142_1_627 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_631 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q) ec8799_6142_1_125 (ec8799_6142_1_429 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_561 K ec_h0 ec_h1 p Q ec8799_6142_1_125 ec8799_6142_1_25 (ec8799_6142_1_429 p) (ec8799_6142_1_629 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_632 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q) ec8799_6142_1_144 (ec8799_6142_1_481 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_577 K ec_h0 ec_h1 p Q ec8799_6142_1_144 (ec8799_6142_1_87 p) (ec8799_6142_1_481 p) (ec8799_6142_1_630 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_633 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_87 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_6142_1_232 ec8799_6142_1_144) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_579 K ec_h0 ec_h1 p Q ec8799_6142_1_144 (ec8799_6142_1_87 p) (ec8799_6142_1_481 p) (ec8799_6142_1_630 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_634 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q) ec8799_6142_1_109 (ec8799_6142_1_404 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_561 K ec_h0 ec_h1 p Q ec8799_6142_1_109 ec8799_6142_1_27 (ec8799_6142_1_404 p) (ec8799_6142_1_631 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_635 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q) ec8799_6142_1_88 (ec8799_6142_1_310 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_561 K ec_h0 ec_h1 p Q ec8799_6142_1_88 ec8799_6142_1_180 (ec8799_6142_1_310 p) (ec8799_6142_1_634 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_636 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_6142_1_180) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_6142_1_215 ec8799_6142_1_88) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_560 K ec_h0 ec_h1 p Q ec8799_6142_1_88 ec8799_6142_1_180 (ec8799_6142_1_310 p) (ec8799_6142_1_634 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_637 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q)) ec8799_6142_1_180 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_6142_1_215 ec8799_6142_1_88) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_558 K ec_h0 ec_h1 p Q ec8799_6142_1_88 ec8799_6142_1_180 (ec8799_6142_1_310 p) (ec8799_6142_1_634 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_638 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q) ec8799_6142_1_136 ec8799_6142_1_441 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_577 K ec_h0 ec_h1 p Q ec8799_6142_1_136 (ec8799_6142_1_200 p) ec8799_6142_1_441 (ec8799_6142_1_632 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_639 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q) ec8799_6142_1_43 ec8799_6142_1_212 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_561 K ec_h0 ec_h1 p Q ec8799_6142_1_43 (ec8799_6142_1_85 p) ec8799_6142_1_212 (ec8799_6142_1_635 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_640 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q) ec8799_6142_1_124 ec8799_6142_1_414 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_577 K ec_h0 ec_h1 p Q ec8799_6142_1_124 ec8799_6142_1_23 ec8799_6142_1_414 (ec8799_6142_1_638 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_641 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q) ec8799_6142_1_13 ec8799_6142_1_119 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_561 K ec_h0 ec_h1 p Q ec8799_6142_1_13 ec8799_6142_1_114 ec8799_6142_1_119 (ec8799_6142_1_639 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_642 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q) ec8799_6142_1_111 ec8799_6142_1_386 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_577 K ec_h0 ec_h1 p Q ec8799_6142_1_111 ec8799_6142_1_24 ec8799_6142_1_386 (ec8799_6142_1_640 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_643 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q) ec8799_6142_1_75 ec8799_6142_1_354 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_577 K ec_h0 ec_h1 p Q ec8799_6142_1_75 ec8799_6142_1_25 ec8799_6142_1_354 (ec8799_6142_1_642 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_644 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q) ec8799_6142_1_49 ec8799_6142_1_296 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_577 K ec_h0 ec_h1 p Q ec8799_6142_1_49 ec8799_6142_1_27 ec8799_6142_1_296 (ec8799_6142_1_643 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_645 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q) ec8799_6142_1_1 ec8799_6142_1_122 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_577 K ec_h0 ec_h1 p Q ec8799_6142_1_1 ec8799_6142_1_180 ec8799_6142_1_122 (ec8799_6142_1_644 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_646 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec8799_6142_1_180) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_6142_1_232 ec8799_6142_1_1) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_576 K ec_h0 ec_h1 p Q ec8799_6142_1_1 ec8799_6142_1_180 ec8799_6142_1_122 (ec8799_6142_1_644 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_647 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 127)) ec8799_6142_1_457) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_582 K ec_h0 ec_h1 p Q ec8799_6142_1_457 Bool.false (nat_lit 127) (ec8799_6142_1_581 K ec_h0 ec_h1 p Q (ec8799_6142_1_206 p) (ec8799_6142_1_107 p) ec8799_6142_1_369 ec8799_6142_1_345 (ec8799_6142_1_576 K ec_h0 ec_h1 p Q ec8799_6142_1_196 (ec8799_6142_1_206 p) (ec8799_6142_1_546 K ec_h0 ec_h1 p Q) (ec8799_6142_1_610 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_586 K ec_h0 ec_h1 p Q (ec8799_6142_1_87 p) ec8799_6142_1_337 (nat_lit 400) (ec8799_6142_1_633 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_156 p))

private theorem ec8799_6142_1_648 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 127)) ec8799_6142_1_433) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_563 K ec_h0 ec_h1 p Q ec8799_6142_1_433 Bool.false (nat_lit 127) (ec8799_6142_1_565 K ec_h0 ec_h1 p Q ec8799_6142_1_58 ec8799_6142_1_24 ec8799_6142_1_336 ec8799_6142_1_316 (ec8799_6142_1_567 K ec_h0 ec_h1 p Q ec8799_6142_1_23 ec8799_6142_1_326 (nat_lit 6) (ec8799_6142_1_560 K ec_h0 ec_h1 p Q ec8799_6142_1_150 ec8799_6142_1_23 (ec8799_6142_1_475 p) (ec8799_6142_1_622 K ec_h0 ec_h1 p Q))) (ec8799_6142_1_558 K ec_h0 ec_h1 p Q ec8799_6142_1_135 ec8799_6142_1_24 (ec8799_6142_1_458 p) (ec8799_6142_1_625 K ec_h0 ec_h1 p Q)) ec8799_6142_1_90)

private theorem ec8799_6142_1_649 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 127)) ec8799_6142_1_448) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_6142_1_582 K ec_h0 ec_h1 p Q ec8799_6142_1_448 Bool.false (nat_lit 127) (ec8799_6142_1_585 K ec_h0 ec_h1 p Q (ec8799_6142_1_74 K ec_h0 ec_h1 Q) (ec8799_6142_1_87 p) ec8799_6142_1_363 ec8799_6142_1_337 (ec8799_6142_1_576 K ec_h0 ec_h1 p Q ec8799_6142_1_181 (ec8799_6142_1_74 K ec_h0 ec_h1 Q) (ec8799_6142_1_535 K ec_h0 ec_h1 p Q) (ec8799_6142_1_614 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_633 K ec_h0 ec_h1 p Q) (ec8799_6142_1_165 K ec_h0 ec_h1 p Q hq))

private theorem ec8799_6142_1_650 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) (Nat.add ec8799_6142_1_208 ec8799_6142_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_544 p ec8799_6142_1_114 (ec8799_6142_1_85 p) ec8799_6142_1_208 ec8799_6142_1_230 (ec8799_6142_1_541 p (nat_lit 1) ec8799_6142_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11672240)) (ec8799_6142_1_628 p)) (ec8799_6142_1_542 p ec8799_6142_1_53 (ec8799_6142_1_85 p) ec8799_6142_1_213 (ec8799_6142_1_624 p)) (ec8799_6142_1_598 p)

private theorem ec8799_6142_1_651 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 2549)) ec8799_6142_1_260) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_582 K ec_h0 ec_h1 p Q ec8799_6142_1_260 Bool.true (nat_lit 2549) (ec8799_6142_1_587 K ec_h0 ec_h1 p Q OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_6142_1_62 (nat_lit 0) ec8799_6142_1_248 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_6142_1_575 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_579 K ec_h0 ec_h1 p Q (nat_lit 1) ec8799_6142_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 236976)) (ec8799_6142_1_645 K ec_h0 ec_h1 p Q)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec8799_6142_1_652 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_6142_1_61 ec8799_6142_1_24)) (Nat.add ec8799_6142_1_318 ec8799_6142_1_311) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) ec8799_6142_1_61 ec8799_6142_1_24 ec8799_6142_1_318 ec8799_6142_1_311 (ec8799_6142_1_567 K ec_h0 ec_h1 p Q ec8799_6142_1_25 ec8799_6142_1_307 (nat_lit 6) (ec8799_6142_1_560 K ec_h0 ec_h1 p Q ec8799_6142_1_125 ec8799_6142_1_25 (ec8799_6142_1_429 p) (ec8799_6142_1_629 K ec_h0 ec_h1 p Q))) (ec8799_6142_1_560 K ec_h0 ec_h1 p Q ec8799_6142_1_135 ec8799_6142_1_24 (ec8799_6142_1_458 p) (ec8799_6142_1_625 K ec_h0 ec_h1 p Q))

private theorem ec8799_6142_1_653 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) (Nat.mul (Nat.succ (nat_lit 51327)) ec8799_6142_1_378) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_545 p ec8799_6142_1_378 Bool.false (nat_lit 51327) (ec8799_6142_1_650 p)

private theorem ec8799_6142_1_654 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) ec8799_6142_1_445 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_463 ec8799_6142_1_445) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_584 K ec_h0 ec_h1 p Q ec8799_6142_1_463 ec8799_6142_1_445 Bool.false Bool.false (ec8799_6142_1_647 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_655 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real ec8799_6142_1_114 ec8799_6142_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_278 ec8799_6142_1_377) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_580 K ec_h0 ec_h1 p Q ec8799_6142_1_27 ec8799_6142_1_114 ec8799_6142_1_278 ec8799_6142_1_377 (ec8799_6142_1_576 K ec_h0 ec_h1 p Q ec8799_6142_1_49 ec8799_6142_1_27 ec8799_6142_1_296 (ec8799_6142_1_643 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_579 K ec_h0 ec_h1 p Q ec8799_6142_1_211 ec8799_6142_1_114 (ec8799_6142_1_553 K ec_h0 ec_h1 p Q) (ec8799_6142_1_604 K ec_h0 ec_h1 p Q))

private theorem ec8799_6142_1_656 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_278 ec8799_6142_1_377) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_655 K ec_h0 ec_h1 p Q ec8799_6142_1_168

private theorem ec8799_6142_1_657 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_262 ec8799_6142_1_349) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_562 K ec_h0 ec_h1 p Q (ec8799_6142_1_85 p) (ec8799_6142_1_87 p) ec8799_6142_1_262 ec8799_6142_1_349 (ec8799_6142_1_560 K ec_h0 ec_h1 p Q ec8799_6142_1_43 (ec8799_6142_1_85 p) ec8799_6142_1_212 (ec8799_6142_1_635 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_615 K ec_h0 ec_h1 p Q) (ec8799_6142_1_600 p)

private theorem ec8799_6142_1_658 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) ec8799_6142_1_464 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_453 ec8799_6142_1_464) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_6142_1_584 K ec_h0 ec_h1 p Q ec8799_6142_1_453 ec8799_6142_1_464 Bool.false Bool.true (ec8799_6142_1_649 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_659 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) ec8799_6142_1_402 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_286 ec8799_6142_1_402) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_584 K ec_h0 ec_h1 p Q ec8799_6142_1_286 ec8799_6142_1_402 Bool.true Bool.false (ec8799_6142_1_651 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_660 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec8799_6142_1_205 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_6142_1_201 p) ec8799_6142_1_199) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) (Nat.add ec8799_6142_1_244 ec8799_6142_1_411) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_544 p (ec8799_6142_1_205 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_6142_1_201 p) ec8799_6142_1_199) ec8799_6142_1_244 ec8799_6142_1_411 (ec8799_6142_1_541 p ec8799_6142_1_71 (ec8799_6142_1_205 p) (ec8799_6142_1_309 p) (ec8799_6142_1_621 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_6142_1_539 p) (ec8799_6142_1_201 p) ec8799_6142_1_199 ec8799_6142_1_298 ec8799_6142_1_291 (ec8799_6142_1_542 p ec8799_6142_1_137 (ec8799_6142_1_201 p) (ec8799_6142_1_478 p) (ec8799_6142_1_611 p)) (ec8799_6142_1_543 p ec8799_6142_1_180 ec8799_6142_1_280 (nat_lit 1) (ec8799_6142_1_619 p)))

private theorem ec8799_6142_1_661 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) ec8799_6142_1_27 ec8799_6142_1_293 → @Eq Real ec8799_6142_1_27 ec8799_6142_1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_423 ec8799_6142_1_293) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_565 K ec_h0 ec_h1 p Q ec8799_6142_1_116 ec8799_6142_1_27 ec8799_6142_1_423 ec8799_6142_1_293 (ec8799_6142_1_652 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_662 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) ec8799_6142_1_504 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) (Nat.add ec8799_6142_1_384 ec8799_6142_1_504) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_548 p ec8799_6142_1_384 ec8799_6142_1_504 Bool.false Bool.false (ec8799_6142_1_653 p)

private theorem ec8799_6142_1_663 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 127)) ec8799_6142_1_421) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_563 K ec_h0 ec_h1 p Q ec8799_6142_1_421 Bool.false (nat_lit 127) (ec8799_6142_1_657 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_664 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 127)) ec8799_6142_1_436) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_582 K ec_h0 ec_h1 p Q ec8799_6142_1_436 Bool.false (nat_lit 127) (ec8799_6142_1_656 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_665 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE ec8799_6142_1_197 ec8799_6142_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_294 ec8799_6142_1_343) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_562 K ec_h0 ec_h1 p Q ec8799_6142_1_197 ec8799_6142_1_56 ec8799_6142_1_294 ec8799_6142_1_343 (ec8799_6142_1_567 K ec_h0 ec_h1 p Q ec8799_6142_1_180 ec8799_6142_1_279 (nat_lit 594) (ec8799_6142_1_636 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_569 K ec_h0 ec_h1 p Q ec8799_6142_1_23 ec8799_6142_1_320 (nat_lit 256) (ec8799_6142_1_558 K ec_h0 ec_h1 p Q ec8799_6142_1_150 ec8799_6142_1_23 (ec8799_6142_1_475 p) (ec8799_6142_1_622 K ec_h0 ec_h1 p Q)))

private theorem ec8799_6142_1_666 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_294 ec8799_6142_1_343) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_665 K ec_h0 ec_h1 p Q ec8799_6142_1_134

private theorem ec8799_6142_1_667 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real ec8799_6142_1_25 ec8799_6142_1_180 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_279 ec8799_6142_1_308) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_565 K ec_h0 ec_h1 p Q ec8799_6142_1_180 ec8799_6142_1_25 ec8799_6142_1_279 ec8799_6142_1_308 (ec8799_6142_1_636 K ec_h0 ec_h1 p Q) (ec8799_6142_1_558 K ec_h0 ec_h1 p Q ec8799_6142_1_125 ec8799_6142_1_25 (ec8799_6142_1_429 p) (ec8799_6142_1_629 K ec_h0 ec_h1 p Q))

private theorem ec8799_6142_1_668 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_279 ec8799_6142_1_308) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_667 K ec_h0 ec_h1 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec8799_6142_1_669 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LT.lt Real Real.instLT (ec8799_6142_1_200 p) (ec8799_6142_1_285 K ec_h0 ec_h1 p Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_319 ec8799_6142_1_348) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_587 K ec_h0 ec_h1 p Q (ec8799_6142_1_200 p) (ec8799_6142_1_285 K ec_h0 ec_h1 p Q) ec8799_6142_1_319 ec8799_6142_1_348 (ec8799_6142_1_576 K ec_h0 ec_h1 p Q ec8799_6142_1_136 (ec8799_6142_1_200 p) ec8799_6142_1_441 (ec8799_6142_1_632 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_579 K ec_h0 ec_h1 p Q ec8799_6142_1_161 (ec8799_6142_1_285 K ec_h0 ec_h1 p Q) (ec8799_6142_1_497 p) (ec8799_6142_1_627 K ec_h0 ec_h1 p Q))

private theorem ec8799_6142_1_670 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) ec8799_6142_1_498 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_427 ec8799_6142_1_498) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_568 K ec_h0 ec_h1 p Q ec8799_6142_1_427 ec8799_6142_1_498 Bool.false Bool.false (ec8799_6142_1_663 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_671 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 2)) ec8799_6142_1_425) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_563 K ec_h0 ec_h1 p Q ec8799_6142_1_425 Bool.false (nat_lit 2) (ec8799_6142_1_666 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_672 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 767)) ec8799_6142_1_412) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_563 K ec_h0 ec_h1 p Q ec8799_6142_1_412 Bool.false (nat_lit 767) (ec8799_6142_1_668 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_673 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) ec8799_6142_1_459 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_430 ec8799_6142_1_459) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_568 K ec_h0 ec_h1 p Q ec8799_6142_1_430 ec8799_6142_1_459 Bool.false Bool.true (ec8799_6142_1_671 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_674 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) ec8799_6142_1_435 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_417 ec8799_6142_1_435) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_568 K ec_h0 ec_h1 p Q ec8799_6142_1_417 ec8799_6142_1_435 Bool.false Bool.false (ec8799_6142_1_672 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_675 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (ec8799_6142_1_200 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 402) (ec8799_6142_1_87 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_353 ec8799_6142_1_327) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_580 K ec_h0 ec_h1 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 402) (ec8799_6142_1_87 p)) (ec8799_6142_1_200 p) ec8799_6142_1_353 ec8799_6142_1_327 (ec8799_6142_1_583 K ec_h0 ec_h1 p Q (ec8799_6142_1_87 p) ec8799_6142_1_335 (nat_lit 402) (ec8799_6142_1_576 K ec_h0 ec_h1 p Q ec8799_6142_1_144 (ec8799_6142_1_87 p) (ec8799_6142_1_481 p) (ec8799_6142_1_630 K ec_h0 ec_h1 p Q))) (ec8799_6142_1_579 K ec_h0 ec_h1 p Q ec8799_6142_1_136 (ec8799_6142_1_200 p) ec8799_6142_1_441 (ec8799_6142_1_632 K ec_h0 ec_h1 p Q))

private theorem ec8799_6142_1_676 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_353 ec8799_6142_1_327) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_675 K ec_h0 ec_h1 p Q (ec8799_6142_1_152 p).2.1

private theorem ec8799_6142_1_677 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real ec8799_6142_1_114 ec8799_6142_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_289 ec8799_6142_1_251) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_565 K ec_h0 ec_h1 p Q ec8799_6142_1_27 ec8799_6142_1_114 ec8799_6142_1_289 ec8799_6142_1_251 (ec8799_6142_1_560 K ec_h0 ec_h1 p Q ec8799_6142_1_109 ec8799_6142_1_27 (ec8799_6142_1_404 p) (ec8799_6142_1_631 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_558 K ec_h0 ec_h1 p Q ec8799_6142_1_13 ec8799_6142_1_114 ec8799_6142_1_119 (ec8799_6142_1_639 K ec_h0 ec_h1 p Q))

private theorem ec8799_6142_1_678 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_289 ec8799_6142_1_251) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_677 K ec_h0 ec_h1 p Q ec8799_6142_1_168

private theorem ec8799_6142_1_679 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 127)) ec8799_6142_1_437) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_582 K ec_h0 ec_h1 p Q ec8799_6142_1_437 Bool.false (nat_lit 127) (ec8799_6142_1_676 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_680 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 127)) ec8799_6142_1_403) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_563 K ec_h0 ec_h1 p Q ec8799_6142_1_403 Bool.false (nat_lit 127) (ec8799_6142_1_678 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_681 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 132528) ec8799_6142_1_215 (Nat.add (Nat.add ec8799_6142_1_588 ec8799_6142_1_594) (Nat.mul (Nat.succ n) (Nat.add (ec8799_6142_1_226 ec8799_6142_1_162) (Nat.add ec8799_6142_1_373 ec8799_6142_1_288))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q)) (Nat.add ec8799_6142_1_588 ec8799_6142_1_594) Bool.true → @LT.lt Real Real.instLT (ec8799_6142_1_385 K ec_h0 ec_h1 p Q) (ec8799_6142_1_205 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_588 ec8799_6142_1_594) (ec8799_6142_1_385 K ec_h0 ec_h1 p Q) (ec8799_6142_1_205 p) (Nat.add ec8799_6142_1_373 ec8799_6142_1_288) (ec8799_6142_1_226 ec8799_6142_1_162) (ec8799_6142_1_566 K ec_h0 ec_h1 p Q (ec8799_6142_1_284 K ec_h0 ec_h1 p Q) ec8799_6142_1_199 ec8799_6142_1_373 ec8799_6142_1_288 (ec8799_6142_1_558 K ec_h0 ec_h1 p Q ec8799_6142_1_210 (ec8799_6142_1_284 K ec_h0 ec_h1 p Q) (ec8799_6142_1_550 K ec_h0 ec_h1 p Q) (ec8799_6142_1_557 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_569 K ec_h0 ec_h1 p Q ec8799_6142_1_180 ec8799_6142_1_277 (nat_lit 1) (ec8799_6142_1_637 K ec_h0 ec_h1 p Q))) (ec8799_6142_1_560 K ec_h0 ec_h1 p Q ec8799_6142_1_162 (ec8799_6142_1_205 p) (ec8799_6142_1_484 p) (ec8799_6142_1_616 K ec_h0 ec_h1 p Q))

private theorem ec8799_6142_1_682 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 132528) ec8799_6142_1_215 (Nat.add (Nat.add ec8799_6142_1_588 ec8799_6142_1_594) (Nat.mul (Nat.succ (nat_lit 63)) (Nat.add (ec8799_6142_1_226 ec8799_6142_1_162) (Nat.add ec8799_6142_1_373 ec8799_6142_1_288))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q)) (Nat.add ec8799_6142_1_588 ec8799_6142_1_594) Bool.true → @LT.lt Real Real.instLT (ec8799_6142_1_385 K ec_h0 ec_h1 p Q) (ec8799_6142_1_205 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_681 K ec_h0 ec_h1 p Q (nat_lit 63)

private theorem ec8799_6142_1_683 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132528) ec8799_6142_1_215 (ec8799_6142_1_554 K ec_h0 ec_h1 p Q)) (Nat.add ec8799_6142_1_588 ec8799_6142_1_594) Bool.true → @LT.lt Real Real.instLT (ec8799_6142_1_385 K ec_h0 ec_h1 p Q) (ec8799_6142_1_205 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_682 K ec_h0 ec_h1 p Q ((by decide +kernel))

private theorem ec8799_6142_1_684 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real ec8799_6142_1_180 ec8799_6142_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_228 ec8799_6142_1_277) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_565 K ec_h0 ec_h1 p Q ec8799_6142_1_62 ec8799_6142_1_180 ec8799_6142_1_228 ec8799_6142_1_277 (ec8799_6142_1_560 K ec_h0 ec_h1 p Q (nat_lit 1) ec8799_6142_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 132528)) (ec8799_6142_1_641 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_637 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_685 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE ec8799_6142_1_114 (ec8799_6142_1_85 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_247 ec8799_6142_1_263) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_562 K ec_h0 ec_h1 p Q ec8799_6142_1_114 (ec8799_6142_1_85 p) ec8799_6142_1_247 ec8799_6142_1_263 (ec8799_6142_1_560 K ec_h0 ec_h1 p Q ec8799_6142_1_13 ec8799_6142_1_114 ec8799_6142_1_119 (ec8799_6142_1_639 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_558 K ec_h0 ec_h1 p Q ec8799_6142_1_43 (ec8799_6142_1_85 p) ec8799_6142_1_212 (ec8799_6142_1_635 K ec_h0 ec_h1 p Q))

private theorem ec8799_6142_1_686 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_228 ec8799_6142_1_277) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_684 K ec_h0 ec_h1 p Q ec8799_6142_1_253

private theorem ec8799_6142_1_687 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) ec8799_6142_1_466 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_444 ec8799_6142_1_466) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_584 K ec_h0 ec_h1 p Q ec8799_6142_1_444 ec8799_6142_1_466 Bool.false Bool.false (ec8799_6142_1_679 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_688 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real (ec8799_6142_1_285 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_6142_1_204 p) (ec8799_6142_1_74 K ec_h0 ec_h1 Q)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_352 ec8799_6142_1_454) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_581 K ec_h0 ec_h1 p Q (ec8799_6142_1_285 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_6142_1_204 p) (ec8799_6142_1_74 K ec_h0 ec_h1 Q)) ec8799_6142_1_352 ec8799_6142_1_454 (ec8799_6142_1_576 K ec_h0 ec_h1 p Q ec8799_6142_1_161 (ec8799_6142_1_285 K ec_h0 ec_h1 p Q) (ec8799_6142_1_497 p) (ec8799_6142_1_627 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (ec8799_6142_1_204 p) (ec8799_6142_1_74 K ec_h0 ec_h1 Q) ec8799_6142_1_358 ec8799_6142_1_361 (ec8799_6142_1_579 K ec_h0 ec_h1 p Q ec8799_6142_1_174 (ec8799_6142_1_204 p) (ec8799_6142_1_515 K ec_h0 ec_h1 p Q) (ec8799_6142_1_623 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_579 K ec_h0 ec_h1 p Q ec8799_6142_1_181 (ec8799_6142_1_74 K ec_h0 ec_h1 Q) (ec8799_6142_1_535 K ec_h0 ec_h1 p Q) (ec8799_6142_1_614 K ec_h0 ec_h1 p Q)))

private theorem ec8799_6142_1_689 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 2485)) ec8799_6142_1_392) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_563 K ec_h0 ec_h1 p Q ec8799_6142_1_392 Bool.false (nat_lit 2485) (ec8799_6142_1_686 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_690 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) (Nat.add ec8799_6142_1_255 ec8799_6142_1_396) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_548 p ec8799_6142_1_255 ec8799_6142_1_396 Bool.true Bool.false (ec8799_6142_1_545 p ec8799_6142_1_231 Bool.true (nat_lit 1022421) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_6142_1_539 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_6142_1_62 (nat_lit 0) ec8799_6142_1_217 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_6142_1_539 p)) (ec8799_6142_1_542 p ec8799_6142_1_0 ec8799_6142_1_62 ec8799_6142_1_151 (ec8799_6142_1_626 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec8799_6142_1_545 p ec8799_6142_1_387 Bool.false (nat_lit 1022421) (ec8799_6142_1_547 p ec8799_6142_1_62 ec8799_6142_1_180 ec8799_6142_1_223 ec8799_6142_1_280 (ec8799_6142_1_541 p ec8799_6142_1_0 ec8799_6142_1_62 ec8799_6142_1_151 (ec8799_6142_1_626 p)) (ec8799_6142_1_619 p) ec8799_6142_1_253))

private theorem ec8799_6142_1_691 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_247 ec8799_6142_1_263) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_685 K ec_h0 ec_h1 p Q (ec8799_6142_1_598 p)

private theorem ec8799_6142_1_692 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real ec8799_6142_1_24 ec8799_6142_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_324 ec8799_6142_1_304) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_580 K ec_h0 ec_h1 p Q ec8799_6142_1_58 ec8799_6142_1_24 ec8799_6142_1_324 ec8799_6142_1_304 (ec8799_6142_1_583 K ec_h0 ec_h1 p Q ec8799_6142_1_23 ec8799_6142_1_314 (nat_lit 6) (ec8799_6142_1_576 K ec_h0 ec_h1 p Q ec8799_6142_1_124 ec8799_6142_1_23 ec8799_6142_1_414 (ec8799_6142_1_638 K ec_h0 ec_h1 p Q))) (ec8799_6142_1_579 K ec_h0 ec_h1 p Q ec8799_6142_1_111 ec8799_6142_1_24 ec8799_6142_1_386 (ec8799_6142_1_640 K ec_h0 ec_h1 p Q))

private theorem ec8799_6142_1_693 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_324 ec8799_6142_1_304) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_692 K ec_h0 ec_h1 p Q ec8799_6142_1_90

private theorem ec8799_6142_1_694 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_472 ec8799_6142_1_465) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_584 K ec_h0 ec_h1 p Q ec8799_6142_1_472 ec8799_6142_1_465 Bool.false Bool.false (ec8799_6142_1_582 K ec_h0 ec_h1 p Q ec8799_6142_1_470 Bool.false (nat_lit 127) (ec8799_6142_1_585 K ec_h0 ec_h1 p Q ec8799_6142_1_114 (ec8799_6142_1_85 p) ec8799_6142_1_379 ec8799_6142_1_383 (ec8799_6142_1_576 K ec_h0 ec_h1 p Q ec8799_6142_1_211 ec8799_6142_1_114 (ec8799_6142_1_553 K ec_h0 ec_h1 p Q) (ec8799_6142_1_604 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_579 K ec_h0 ec_h1 p Q ec8799_6142_1_219 (ec8799_6142_1_85 p) (ec8799_6142_1_556 K ec_h0 ec_h1 p Q) (ec8799_6142_1_578 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_598 p))) (ec8799_6142_1_582 K ec_h0 ec_h1 p Q ec8799_6142_1_460 Bool.false (nat_lit 127) (ec8799_6142_1_585 K ec_h0 ec_h1 p Q (ec8799_6142_1_85 p) (ec8799_6142_1_87 p) ec8799_6142_1_382 ec8799_6142_1_337 (ec8799_6142_1_576 K ec_h0 ec_h1 p Q ec8799_6142_1_219 (ec8799_6142_1_85 p) (ec8799_6142_1_556 K ec_h0 ec_h1 p Q) (ec8799_6142_1_578 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_633 K ec_h0 ec_h1 p Q) (ec8799_6142_1_600 p)))

private theorem ec8799_6142_1_695 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 127)) ec8799_6142_1_391) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_563 K ec_h0 ec_h1 p Q ec8799_6142_1_391 Bool.false (nat_lit 127) (ec8799_6142_1_691 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_696 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 127)) ec8799_6142_1_424) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_582 K ec_h0 ec_h1 p Q ec8799_6142_1_424 Bool.false (nat_lit 127) (ec8799_6142_1_693 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_697 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) (Nat.add ec8799_6142_1_413 ec8799_6142_1_399) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_548 p ec8799_6142_1_413 ec8799_6142_1_399 Bool.false Bool.false (ec8799_6142_1_545 p ec8799_6142_1_408 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec8799_6142_1_539 p) (ec8799_6142_1_201 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec8799_6142_1_87 p)) ec8799_6142_1_297 ec8799_6142_1_275 (ec8799_6142_1_541 p ec8799_6142_1_137 (ec8799_6142_1_201 p) (ec8799_6142_1_478 p) (ec8799_6142_1_611 p)) (ec8799_6142_1_543 p (ec8799_6142_1_87 p) ec8799_6142_1_265 (nat_lit 2) (ec8799_6142_1_620 p)) (ec8799_6142_1_82 p ec8799_6142_1_45 ((by decide +kernel))).2.2.1)) (ec8799_6142_1_545 p ec8799_6142_1_390 Bool.false (nat_lit 51327) (ec8799_6142_1_547 p ec8799_6142_1_27 ec8799_6142_1_114 ec8799_6142_1_305 ec8799_6142_1_209 (ec8799_6142_1_541 p ec8799_6142_1_145 ec8799_6142_1_27 (ec8799_6142_1_499 p) (ec8799_6142_1_609 p)) (ec8799_6142_1_542 p (nat_lit 1) ec8799_6142_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11672240)) (ec8799_6142_1_628 p)) ec8799_6142_1_168))

private theorem ec8799_6142_1_698 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) ec8799_6142_1_534 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_519 ec8799_6142_1_534) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_584 K ec_h0 ec_h1 p Q ec8799_6142_1_519 ec8799_6142_1_534 Bool.false Bool.true (ec8799_6142_1_694 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_699 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_6142_1_61 ec8799_6142_1_24)) (Nat.add ec8799_6142_1_303 ec8799_6142_1_300) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) ec8799_6142_1_61 ec8799_6142_1_24 ec8799_6142_1_303 ec8799_6142_1_300 (ec8799_6142_1_583 K ec_h0 ec_h1 p Q ec8799_6142_1_25 ec8799_6142_1_292 (nat_lit 6) (ec8799_6142_1_576 K ec_h0 ec_h1 p Q ec8799_6142_1_75 ec8799_6142_1_25 ec8799_6142_1_354 (ec8799_6142_1_642 K ec_h0 ec_h1 p Q))) (ec8799_6142_1_576 K ec_h0 ec_h1 p Q ec8799_6142_1_111 ec8799_6142_1_24 ec8799_6142_1_386 (ec8799_6142_1_640 K ec_h0 ec_h1 p Q))

private theorem ec8799_6142_1_700 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) ec8799_6142_1_422 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_431 ec8799_6142_1_422) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_584 K ec_h0 ec_h1 p Q ec8799_6142_1_431 ec8799_6142_1_422 Bool.false Bool.false (ec8799_6142_1_696 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_701 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) ec8799_6142_1_27 ec8799_6142_1_273 → @Eq Real ec8799_6142_1_27 ec8799_6142_1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_419 ec8799_6142_1_273) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_580 K ec_h0 ec_h1 p Q ec8799_6142_1_116 ec8799_6142_1_27 ec8799_6142_1_419 ec8799_6142_1_273 (ec8799_6142_1_699 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_702 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real ec8799_6142_1_27 ec8799_6142_1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_423 ec8799_6142_1_293) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_661 K ec_h0 ec_h1 p Q (ec8799_6142_1_558 K ec_h0 ec_h1 p Q ec8799_6142_1_109 ec8799_6142_1_27 (ec8799_6142_1_404 p) (ec8799_6142_1_631 K ec_h0 ec_h1 p Q))

private theorem ec8799_6142_1_703 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_423 ec8799_6142_1_293) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_702 K ec_h0 ec_h1 p Q ec8799_6142_1_128

private theorem ec8799_6142_1_704 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @LE.le Real Real.instLE ec8799_6142_1_197 ec8799_6142_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_282 ec8799_6142_1_323) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_585 K ec_h0 ec_h1 p Q ec8799_6142_1_197 ec8799_6142_1_56 ec8799_6142_1_282 ec8799_6142_1_323 (ec8799_6142_1_583 K ec_h0 ec_h1 p Q ec8799_6142_1_180 ec8799_6142_1_259 (nat_lit 594) (ec8799_6142_1_646 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_586 K ec_h0 ec_h1 p Q ec8799_6142_1_23 ec8799_6142_1_317 (nat_lit 256) (ec8799_6142_1_579 K ec_h0 ec_h1 p Q ec8799_6142_1_124 ec8799_6142_1_23 ec8799_6142_1_414 (ec8799_6142_1_638 K ec_h0 ec_h1 p Q)))

private theorem ec8799_6142_1_705 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_282 ec8799_6142_1_323) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_704 K ec_h0 ec_h1 p Q ec8799_6142_1_134

private theorem ec8799_6142_1_706 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real ec8799_6142_1_25 ec8799_6142_1_180 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_259 ec8799_6142_1_295) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_580 K ec_h0 ec_h1 p Q ec8799_6142_1_180 ec8799_6142_1_25 ec8799_6142_1_259 ec8799_6142_1_295 (ec8799_6142_1_646 K ec_h0 ec_h1 p Q) (ec8799_6142_1_579 K ec_h0 ec_h1 p Q ec8799_6142_1_75 ec8799_6142_1_25 ec8799_6142_1_354 (ec8799_6142_1_642 K ec_h0 ec_h1 p Q))

private theorem ec8799_6142_1_707 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_259 ec8799_6142_1_295) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_706 K ec_h0 ec_h1 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec8799_6142_1_708 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) (Nat.add ec8799_6142_1_480 ec8799_6142_1_503) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_548 p ec8799_6142_1_480 ec8799_6142_1_503 Bool.false Bool.false (ec8799_6142_1_545 p ec8799_6142_1_479 Bool.false (nat_lit 51327) (ec8799_6142_1_547 p ec8799_6142_1_116 ec8799_6142_1_27 ec8799_6142_1_432 ec8799_6142_1_301 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec8799_6142_1_539 p) ec8799_6142_1_61 ec8799_6142_1_24 ec8799_6142_1_321 ec8799_6142_1_322 (ec8799_6142_1_549 p ec8799_6142_1_25 ec8799_6142_1_315 (nat_lit 6) (ec8799_6142_1_541 p ec8799_6142_1_163 ec8799_6142_1_25 (ec8799_6142_1_507 p) (ec8799_6142_1_605 p))) (ec8799_6142_1_541 p ec8799_6142_1_172 ec8799_6142_1_24 (ec8799_6142_1_514 p) (ec8799_6142_1_595 p))) (ec8799_6142_1_542 p ec8799_6142_1_145 ec8799_6142_1_27 (ec8799_6142_1_499 p) (ec8799_6142_1_609 p)) ec8799_6142_1_128)) (ec8799_6142_1_548 p ec8799_6142_1_420 ec8799_6142_1_443 Bool.false Bool.false (ec8799_6142_1_545 p ec8799_6142_1_416 Bool.false (nat_lit 307967) (ec8799_6142_1_547 p ec8799_6142_1_180 ec8799_6142_1_25 ec8799_6142_1_276 ec8799_6142_1_312 (ec8799_6142_1_618 p) (ec8799_6142_1_542 p ec8799_6142_1_163 ec8799_6142_1_25 (ec8799_6142_1_507 p) (ec8799_6142_1_605 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))) (ec8799_6142_1_545 p ec8799_6142_1_440 Bool.false (nat_lit 51327) (ec8799_6142_1_547 p ec8799_6142_1_58 ec8799_6142_1_24 ec8799_6142_1_350 ec8799_6142_1_325 (ec8799_6142_1_549 p ec8799_6142_1_23 ec8799_6142_1_340 (nat_lit 6) (ec8799_6142_1_541 p ec8799_6142_1_186 ec8799_6142_1_23 (ec8799_6142_1_530 p) (ec8799_6142_1_540 p))) (ec8799_6142_1_542 p ec8799_6142_1_172 ec8799_6142_1_24 (ec8799_6142_1_514 p) (ec8799_6142_1_595 p)) ec8799_6142_1_90)))

private theorem ec8799_6142_1_709 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 127)) ec8799_6142_1_474) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_563 K ec_h0 ec_h1 p Q ec8799_6142_1_474 Bool.false (nat_lit 127) (ec8799_6142_1_703 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_710 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 767)) ec8799_6142_1_406) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_582 K ec_h0 ec_h1 p Q ec8799_6142_1_406 Bool.false (nat_lit 767) (ec8799_6142_1_707 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_711 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 2)) ec8799_6142_1_418) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_582 K ec_h0 ec_h1 p Q ec8799_6142_1_418 Bool.false (nat_lit 2) (ec8799_6142_1_705 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_712 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) ec8799_6142_1_502 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_477 ec8799_6142_1_502) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_568 K ec_h0 ec_h1 p Q ec8799_6142_1_477 ec8799_6142_1_502 Bool.false Bool.false (ec8799_6142_1_709 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_713 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) ec8799_6142_1_531 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) (Nat.add ec8799_6142_1_552 ec8799_6142_1_531) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_548 p ec8799_6142_1_552 ec8799_6142_1_531 Bool.false Bool.false (ec8799_6142_1_708 p)

private theorem ec8799_6142_1_714 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real ec8799_6142_1_180 ec8799_6142_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_246 ec8799_6142_1_258) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_580 K ec_h0 ec_h1 p Q ec8799_6142_1_62 ec8799_6142_1_180 ec8799_6142_1_246 ec8799_6142_1_258 (ec8799_6142_1_576 K ec_h0 ec_h1 p Q (nat_lit 1) ec8799_6142_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 236976)) (ec8799_6142_1_645 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_579 K ec_h0 ec_h1 p Q ec8799_6142_1_1 ec8799_6142_1_180 ec8799_6142_1_122 (ec8799_6142_1_644 K ec_h0 ec_h1 p Q))

private theorem ec8799_6142_1_715 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_246 ec8799_6142_1_258) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_714 K ec_h0 ec_h1 p Q ec8799_6142_1_253

private theorem ec8799_6142_1_716 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 2549)) ec8799_6142_1_393) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_582 K ec_h0 ec_h1 p Q ec8799_6142_1_393 Bool.false (nat_lit 2549) (ec8799_6142_1_715 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_717 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_427 ec8799_6142_1_498) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_6142_1_670 K ec_h0 ec_h1 p Q (ec8799_6142_1_563 K ec_h0 ec_h1 p Q ec8799_6142_1_496 Bool.false (nat_lit 63) (ec8799_6142_1_564 K ec_h0 ec_h1 p Q (ec8799_6142_1_284 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_6142_1_74 K ec_h0 ec_h1 Q) (ec8799_6142_1_206 p)) ec8799_6142_1_372 ec8799_6142_1_455 (ec8799_6142_1_560 K ec_h0 ec_h1 p Q ec8799_6142_1_210 (ec8799_6142_1_284 K ec_h0 ec_h1 p Q) (ec8799_6142_1_550 K ec_h0 ec_h1 p Q) (ec8799_6142_1_557 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_566 K ec_h0 ec_h1 p Q (ec8799_6142_1_74 K ec_h0 ec_h1 Q) (ec8799_6142_1_206 p) ec8799_6142_1_360 ec8799_6142_1_365 (ec8799_6142_1_558 K ec_h0 ec_h1 p Q ec8799_6142_1_182 (ec8799_6142_1_74 K ec_h0 ec_h1 Q) (ec8799_6142_1_517 p) (ec8799_6142_1_608 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_558 K ec_h0 ec_h1 p Q ec8799_6142_1_195 (ec8799_6142_1_206 p) (ec8799_6142_1_532 K ec_h0 ec_h1 p Q) (ec8799_6142_1_603 K ec_h0 ec_h1 p Q))) ((ec8799_6142_1_235 K ec_h0 ec_h1 p Q).2.2.2.2.2.2.2.2.2.2.1 ((ec8799_6142_1_235 K ec_h0 ec_h1 p Q).1 (ec8799_6142_1_50 K ec_h0 ec_h1 Q) (ec8799_6142_1_269 K ec_h0 ec_h1 p Q hq)))))

private theorem ec8799_6142_1_718 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_462 ec8799_6142_1_407) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_568 K ec_h0 ec_h1 p Q ec8799_6142_1_462 ec8799_6142_1_407 Bool.false Bool.false (ec8799_6142_1_563 K ec_h0 ec_h1 p Q ec8799_6142_1_456 Bool.false (nat_lit 63) (ec8799_6142_1_564 K ec_h0 ec_h1 p Q (ec8799_6142_1_206 p) (ec8799_6142_1_107 p) ec8799_6142_1_364 ec8799_6142_1_357 (ec8799_6142_1_560 K ec_h0 ec_h1 p Q ec8799_6142_1_195 (ec8799_6142_1_206 p) (ec8799_6142_1_532 K ec_h0 ec_h1 p Q) (ec8799_6142_1_603 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_569 K ec_h0 ec_h1 p Q (ec8799_6142_1_87 p) ec8799_6142_1_349 (nat_lit 400) (ec8799_6142_1_615 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_156 p))) (ec8799_6142_1_680 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_719 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) (Nat.add ec8799_6142_1_434 ec8799_6142_1_450) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_548 p ec8799_6142_1_434 ec8799_6142_1_450 Bool.false Bool.true (ec8799_6142_1_545 p ec8799_6142_1_428 Bool.false (nat_lit 1202) (ec8799_6142_1_544 p ec8799_6142_1_197 ec8799_6142_1_56 ec8799_6142_1_299 ec8799_6142_1_347 (ec8799_6142_1_549 p ec8799_6142_1_180 ec8799_6142_1_276 (nat_lit 594) (ec8799_6142_1_618 p)) (ec8799_6142_1_543 p ec8799_6142_1_23 ec8799_6142_1_338 (nat_lit 256) (ec8799_6142_1_542 p ec8799_6142_1_186 ec8799_6142_1_23 (ec8799_6142_1_530 p) (ec8799_6142_1_540 p))) ec8799_6142_1_134)) (ec8799_6142_1_690 p)

private theorem ec8799_6142_1_720 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) ec8799_6142_1_518 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) (Nat.add ec8799_6142_1_508 ec8799_6142_1_518) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_548 p ec8799_6142_1_508 ec8799_6142_1_518 Bool.true Bool.false (ec8799_6142_1_719 p)

private theorem ec8799_6142_1_721 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_463 ec8799_6142_1_445) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_654 K ec_h0 ec_h1 p Q (ec8799_6142_1_664 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_722 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_452 ec8799_6142_1_400) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_6142_1_568 K ec_h0 ec_h1 p Q ec8799_6142_1_452 ec8799_6142_1_400 Bool.false Bool.false (ec8799_6142_1_563 K ec_h0 ec_h1 p Q ec8799_6142_1_447 Bool.false (nat_lit 63) (ec8799_6142_1_562 K ec_h0 ec_h1 p Q (ec8799_6142_1_74 K ec_h0 ec_h1 Q) (ec8799_6142_1_87 p) ec8799_6142_1_355 ec8799_6142_1_349 (ec8799_6142_1_560 K ec_h0 ec_h1 p Q ec8799_6142_1_182 (ec8799_6142_1_74 K ec_h0 ec_h1 Q) (ec8799_6142_1_517 p) (ec8799_6142_1_608 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_615 K ec_h0 ec_h1 p Q) (ec8799_6142_1_165 K ec_h0 ec_h1 p Q hq))) (ec8799_6142_1_695 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_723 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_444 ec8799_6142_1_466) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_687 K ec_h0 ec_h1 p Q (ec8799_6142_1_582 K ec_h0 ec_h1 p Q ec8799_6142_1_461 Bool.false (nat_lit 127) (ec8799_6142_1_581 K ec_h0 ec_h1 p Q (ec8799_6142_1_204 p) (ec8799_6142_1_206 p) ec8799_6142_1_356 ec8799_6142_1_375 (ec8799_6142_1_576 K ec_h0 ec_h1 p Q ec8799_6142_1_174 (ec8799_6142_1_204 p) (ec8799_6142_1_515 K ec_h0 ec_h1 p Q) (ec8799_6142_1_623 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_579 K ec_h0 ec_h1 p Q ec8799_6142_1_196 (ec8799_6142_1_206 p) (ec8799_6142_1_546 K ec_h0 ec_h1 p Q) (ec8799_6142_1_610 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec8799_6142_1_193 p) (ec8799_6142_1_189 p) (ec8799_6142_1_94 p))))

private theorem ec8799_6142_1_724 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_417 ec8799_6142_1_435) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_674 K ec_h0 ec_h1 p Q (ec8799_6142_1_648 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_725 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) ec8799_6142_1_533 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_501 ec8799_6142_1_533) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_6142_1_568 K ec_h0 ec_h1 p Q ec8799_6142_1_501 ec8799_6142_1_533 Bool.false Bool.false (ec8799_6142_1_722 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_726 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) ec8799_6142_1_511 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_512 ec8799_6142_1_511) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_584 K ec_h0 ec_h1 p Q ec8799_6142_1_512 ec8799_6142_1_511 Bool.false Bool.false (ec8799_6142_1_723 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_727 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_268 ec8799_6142_1_401) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_568 K ec_h0 ec_h1 p Q ec8799_6142_1_268 ec8799_6142_1_401 Bool.true Bool.false (ec8799_6142_1_563 K ec_h0 ec_h1 p Q ec8799_6142_1_238 Bool.true (nat_lit 2485) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_6142_1_62 (nat_lit 0) ec8799_6142_1_233 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_6142_1_559 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_558 K ec_h0 ec_h1 p Q (nat_lit 1) ec8799_6142_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 132528)) (ec8799_6142_1_641 K ec_h0 ec_h1 p Q)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec8799_6142_1_689 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_728 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Eq Real ec8799_6142_1_27 ec8799_6142_1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_419 ec8799_6142_1_273) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_701 K ec_h0 ec_h1 p Q (ec8799_6142_1_579 K ec_h0 ec_h1 p Q ec8799_6142_1_49 ec8799_6142_1_27 ec8799_6142_1_296 (ec8799_6142_1_643 K ec_h0 ec_h1 p Q))

private theorem ec8799_6142_1_729 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_419 ec8799_6142_1_273) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_728 K ec_h0 ec_h1 p Q ec8799_6142_1_128

private theorem ec8799_6142_1_730 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) (Nat.add ec8799_6142_1_405 ec8799_6142_1_489) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_548 p ec8799_6142_1_405 ec8799_6142_1_489 Bool.false Bool.false (ec8799_6142_1_545 p ec8799_6142_1_398 Bool.false (nat_lit 127) (ec8799_6142_1_547 p (ec8799_6142_1_95 p) (ec8799_6142_1_205 p) ec8799_6142_1_281 ec8799_6142_1_249 (ec8799_6142_1_549 p (ec8799_6142_1_87 p) ec8799_6142_1_264 (nat_lit 403) (ec8799_6142_1_541 p ec8799_6142_1_101 (ec8799_6142_1_87 p) (ec8799_6142_1_409 p) (ec8799_6142_1_617 p))) (ec8799_6142_1_542 p ec8799_6142_1_71 (ec8799_6142_1_205 p) (ec8799_6142_1_309 p) (ec8799_6142_1_621 p)) (ec8799_6142_1_155 p))) (ec8799_6142_1_697 p)

private theorem ec8799_6142_1_731 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ (nat_lit 127)) ec8799_6142_1_471) Bool.false :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_582 K ec_h0 ec_h1 p Q ec8799_6142_1_471 Bool.false (nat_lit 127) (ec8799_6142_1_729 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_732 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) ec8799_6142_1_410 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_473 ec8799_6142_1_410) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_584 K ec_h0 ec_h1 p Q ec8799_6142_1_473 ec8799_6142_1_410 Bool.false Bool.false (ec8799_6142_1_731 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_733 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_449 ec8799_6142_1_505) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_568 K ec_h0 ec_h1 p Q ec8799_6142_1_449 ec8799_6142_1_505 Bool.false Bool.false (ec8799_6142_1_563 K ec_h0 ec_h1 p Q ec8799_6142_1_446 Bool.false (nat_lit 63) (ec8799_6142_1_565 K ec_h0 ec_h1 p Q (ec8799_6142_1_95 p) (ec8799_6142_1_205 p) ec8799_6142_1_359 ec8799_6142_1_341 (ec8799_6142_1_567 K ec_h0 ec_h1 p Q (ec8799_6142_1_87 p) ec8799_6142_1_346 (nat_lit 403) (ec8799_6142_1_560 K ec_h0 ec_h1 p Q ec8799_6142_1_175 (ec8799_6142_1_87 p) (ec8799_6142_1_506 p) (ec8799_6142_1_612 K ec_h0 ec_h1 p Q))) (ec8799_6142_1_558 K ec_h0 ec_h1 p Q ec8799_6142_1_162 (ec8799_6142_1_205 p) (ec8799_6142_1_484 p) (ec8799_6142_1_616 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_155 p))) (ec8799_6142_1_718 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_734 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_286 ec8799_6142_1_402) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_659 K ec_h0 ec_h1 p Q (ec8799_6142_1_716 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_735 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_431 ec8799_6142_1_422) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_700 K ec_h0 ec_h1 p Q (ec8799_6142_1_711 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_736 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_430 ec8799_6142_1_459) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_673 K ec_h0 ec_h1 p Q (ec8799_6142_1_727 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_737 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) ec8799_6142_1_537 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_509 ec8799_6142_1_537) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_568 K ec_h0 ec_h1 p Q ec8799_6142_1_509 ec8799_6142_1_537 Bool.true Bool.false (ec8799_6142_1_736 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_738 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_453 ec8799_6142_1_464) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_6142_1_658 K ec_h0 ec_h1 p Q hq (ec8799_6142_1_734 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_739 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_477 ec8799_6142_1_502) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_712 K ec_h0 ec_h1 p Q (ec8799_6142_1_724 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_740 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) ec8799_6142_1_570 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_513 ec8799_6142_1_570) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_6142_1_584 K ec_h0 ec_h1 p Q ec8799_6142_1_513 ec8799_6142_1_570 Bool.true Bool.false (ec8799_6142_1_738 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_741 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) ec8799_6142_1_573 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_551 ec8799_6142_1_573) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_568 K ec_h0 ec_h1 p Q ec8799_6142_1_551 ec8799_6142_1_573 Bool.false Bool.false (ec8799_6142_1_739 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_742 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_501 ec8799_6142_1_533) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_6142_1_725 K ec_h0 ec_h1 p Q hq (ec8799_6142_1_717 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_743 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_473 ec8799_6142_1_410) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_732 K ec_h0 ec_h1 p Q (ec8799_6142_1_710 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_744 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) ec8799_6142_1_500 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_510 ec8799_6142_1_500) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_584 K ec_h0 ec_h1 p Q ec8799_6142_1_510 ec8799_6142_1_500 Bool.false Bool.false (ec8799_6142_1_743 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_745 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_512 ec8799_6142_1_511) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_726 K ec_h0 ec_h1 p Q (ec8799_6142_1_721 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_746 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) (Nat.add ec8799_6142_1_508 ec8799_6142_1_518) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_720 p (ec8799_6142_1_730 p)

private theorem ec8799_6142_1_747 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) ec8799_6142_1_590 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_539 p) (Nat.add ec8799_6142_1_571 ec8799_6142_1_590) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_6142_1_548 p ec8799_6142_1_571 ec8799_6142_1_590 Bool.true Bool.false (ec8799_6142_1_746 p)

private theorem ec8799_6142_1_748 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_509 ec8799_6142_1_537) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_737 K ec_h0 ec_h1 p Q (ec8799_6142_1_733 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_749 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) ec8799_6142_1_594 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_588 ec8799_6142_1_594) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_568 K ec_h0 ec_h1 p Q ec8799_6142_1_588 ec8799_6142_1_594 Bool.true Bool.false (ec8799_6142_1_748 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_750 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_510 ec8799_6142_1_500) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_744 K ec_h0 ec_h1 p Q (ec8799_6142_1_735 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_751 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) ec8799_6142_1_589 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_555 ec8799_6142_1_589) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_584 K ec_h0 ec_h1 p Q ec8799_6142_1_555 ec8799_6142_1_589 Bool.false Bool.true (ec8799_6142_1_750 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_752 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_551 ec8799_6142_1_573) (Bool.or Bool.false Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_6142_1_741 K ec_h0 ec_h1 p Q (ec8799_6142_1_742 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_753 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_513 ec8799_6142_1_570) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_6142_1_740 K ec_h0 ec_h1 p Q hq (ec8799_6142_1_745 K ec_h0 ec_h1 p Q)

private theorem ec8799_6142_1_754 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) ec8799_6142_1_596 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_591 ec8799_6142_1_596) (Bool.or Bool.true Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_6142_1_584 K ec_h0 ec_h1 p Q ec8799_6142_1_591 ec8799_6142_1_596 Bool.true Bool.true (ec8799_6142_1_753 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_755 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_559 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_588 ec8799_6142_1_594) (Bool.or Bool.true Bool.false) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_6142_1_749 K ec_h0 ec_h1 p Q (ec8799_6142_1_752 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_756 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → @LT.lt Real Real.instLT (ec8799_6142_1_385 K ec_h0 ec_h1 p Q) (ec8799_6142_1_205 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_6142_1_683 K ec_h0 ec_h1 p Q (ec8799_6142_1_755 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_757 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_6142_1_187 p) (ec8799_6142_1_283 K ec_h0 ec_h1 p Q) → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec8799_6142_1_187 p) (ec8799_6142_1_283 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_205 p) (ec8799_6142_1_385 K ec_h0 ec_h1 p Q) (ec8799_6142_1_224 p (ec8799_6142_1_266 K ec_h0 ec_h1 p Q) (ec8799_6142_1_270 K ec_h0 ec_h1 p Q hq)) (ec8799_6142_1_756 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_758 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → @LT.lt Real Real.instLT (ec8799_6142_1_283 K ec_h0 ec_h1 p Q) (ec8799_6142_1_187 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec8799_6142_1_187 p) (ec8799_6142_1_283 K ec_h0 ec_h1 p Q) (ec8799_6142_1_757 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_759 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_178 ec8799_6142_1_176) Bool.true :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_6142_1_526 K ec_h0 ec_h1 p Q (ec8799_6142_1_283 K ec_h0 ec_h1 p Q) (ec8799_6142_1_187 p) ec8799_6142_1_178 ec8799_6142_1_176 (ec8799_6142_1_527 K ec_h0 ec_h1 p Q (ec8799_6142_1_266 K ec_h0 ec_h1 p Q) ec8799_6142_1_158 (nat_lit 2) (ec8799_6142_1_523 K ec_h0 ec_h1 p Q ec8799_6142_1_34 (ec8799_6142_1_266 K ec_h0 ec_h1 p Q) (ec8799_6142_1_397 K ec_h0 ec_h1 p Q) (ec8799_6142_1_602 K ec_h0 ec_h1 p Q))) (ec8799_6142_1_601 K ec_h0 ec_h1 p Q) (ec8799_6142_1_758 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_760 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_287 ec8799_6142_1_302) (Bool.or Bool.false Bool.true) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_6142_1_525 K ec_h0 ec_h1 p Q ec8799_6142_1_287 ec8799_6142_1_302 Bool.false Bool.true (ec8799_6142_1_529 K ec_h0 ec_h1 p Q ec8799_6142_1_261 Bool.false (nat_lit 1) (ec8799_6142_1_528 K ec_h0 ec_h1 p Q (ec8799_6142_1_267 K ec_h0 ec_h1 p Q) (ec8799_6142_1_266 K ec_h0 ec_h1 p Q) ec8799_6142_1_146 ec8799_6142_1_157 (ec8799_6142_1_523 K ec_h0 ec_h1 p Q ec8799_6142_1_16 (ec8799_6142_1_267 K ec_h0 ec_h1 p Q) (ec8799_6142_1_220 p) (ec8799_6142_1_606 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_521 K ec_h0 ec_h1 p Q ec8799_6142_1_34 (ec8799_6142_1_266 K ec_h0 ec_h1 p Q) (ec8799_6142_1_397 K ec_h0 ec_h1 p Q) (ec8799_6142_1_602 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_193 p) (ec8799_6142_1_189 p) (ec8799_6142_1_267 K ec_h0 ec_h1 p Q) (ec8799_6142_1_266 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec8799_6142_1_131 K ec_h0 ec_h1 Q (ec8799_6142_1_193 p)) (ec8799_6142_1_267 K ec_h0 ec_h1 p Q) (ec8799_6142_1_351 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_193 p) (ec8799_6142_1_164 K ec_h0 ec_h1 Q) (ec8799_6142_1_274 p) (ec8799_6142_1_351 K ec_h0 ec_h1 p Q) (ec8799_6142_1_65 K ec_h0 ec_h1 Q) (ec8799_6142_1_198 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec8799_6142_1_48 K ec_h0 ec_h1 Q) ec8799_6142_1_62 (ec8799_6142_1_274 p) (ec8799_6142_1_274 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec8799_6142_1_274 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec8799_6142_1_193 p) (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_274 p) (ec8799_6142_1_164 K ec_h0 ec_h1 Q) (ec8799_6142_1_351 K ec_h0 ec_h1 p Q) (ec8799_6142_1_198 p) (ec8799_6142_1_65 K ec_h0 ec_h1 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_274 p) ec8799_6142_1_62 (ec8799_6142_1_274 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec8799_6142_1_274 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec8799_6142_1_266 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_94 p)))) (ec8799_6142_1_759 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_761 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_575 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_582 K ec_h0 ec_h1 p Q

private theorem ec8799_6142_1_763 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), Not (ec8799_6142_1_19 (ec8799_6142_1_267 K ec_h0 ec_h1 p Q) (ec8799_6142_1_188 p)) → @LT.lt Real Real.instLT (ec8799_6142_1_188 p) (ec8799_6142_1_762 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (h : Not (ec8799_6142_1_19 (ec8799_6142_1_267 K ec_h0 ec_h1 p Q) (ec8799_6142_1_188 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec8799_6142_1_762 K ec_h0 ec_h1 p Q) (ec8799_6142_1_188 p) h

private theorem ec8799_6142_1_764 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → Not (ec8799_6142_1_19 (ec8799_6142_1_267 K ec_h0 ec_h1 p Q) (ec8799_6142_1_188 p)) → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (h : Not (ec8799_6142_1_19 (ec8799_6142_1_267 K ec_h0 ec_h1 p Q) (ec8799_6142_1_188 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 236976) ec8799_6142_1_232 (ec8799_6142_1_572 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_591 ec8799_6142_1_596) (ec8799_6142_1_754 K ec_h0 ec_h1 p Q hq (ec8799_6142_1_751 K ec_h0 ec_h1 p Q (ec8799_6142_1_698 K ec_h0 ec_h1 p Q (ec8799_6142_1_584 K ec_h0 ec_h1 p Q ec8799_6142_1_495 ec8799_6142_1_442 Bool.false Bool.true (ec8799_6142_1_761 K ec_h0 ec_h1 p Q ec8799_6142_1_493 Bool.false (nat_lit 127) (ec8799_6142_1_688 K ec_h0 ec_h1 p Q ((ec8799_6142_1_241 K ec_h0 ec_h1 p Q).2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_188 p) (ec8799_6142_1_762 K ec_h0 ec_h1 p Q) (ec8799_6142_1_63 p ec8799_6142_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 201))).1 (ec8799_6142_1_763 K ec_h0 ec_h1 p Q h))))) (ec8799_6142_1_761 K ec_h0 ec_h1 p Q ec8799_6142_1_438 Bool.true (nat_lit 127) (ec8799_6142_1_669 K ec_h0 ec_h1 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec8799_6142_1_188 p) (ec8799_6142_1_762 K ec_h0 ec_h1 p Q) (ec8799_6142_1_763 K ec_h0 ec_h1 p Q h) ((ec8799_6142_1_152 p).1 (ec8799_6142_1_166 K ec_h0 ec_h1 p Q hq))))))))) ((by decide +kernel))

private theorem ec8799_6142_1_765 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → ec8799_6142_1_19 (ec8799_6142_1_267 K ec_h0 ec_h1 p Q) (ec8799_6142_1_188 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ @Classical.byContradiction (ec8799_6142_1_19 (ec8799_6142_1_267 K ec_h0 ec_h1 p Q) (ec8799_6142_1_188 p)) (ec8799_6142_1_764 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_766 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → And (ec8799_6142_1_19 ec8799_6142_1_67 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_19 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q) (ec8799_6142_1_187 p)) → And (ec8799_6142_1_19 (ec8799_6142_1_267 K ec_h0 ec_h1 p Q) (ec8799_6142_1_188 p)) (And (ec8799_6142_1_19 ec8799_6142_1_67 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_19 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q) (ec8799_6142_1_187 p))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ @And.intro (ec8799_6142_1_19 (ec8799_6142_1_267 K ec_h0 ec_h1 p Q) (ec8799_6142_1_188 p)) (And (ec8799_6142_1_19 ec8799_6142_1_67 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_19 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q) (ec8799_6142_1_187 p))) (ec8799_6142_1_765 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_767 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_529 K ec_h0 ec_h1 p Q

private theorem ec8799_6142_1_768 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_525 K ec_h0 ec_h1 p Q

private theorem ec8799_6142_1_769 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_6142_1_118 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_523 K ec_h0 ec_h1 p Q

private theorem ec8799_6142_1_771 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_520 K ec_h0 ec_h1 p Q

private theorem ec8799_6142_1_772 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_6142_1_118 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_521 K ec_h0 ec_h1 p Q

private theorem ec8799_6142_1_774 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q) ec8799_6142_1_16 (ec8799_6142_1_220 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_607 K ec_h0 ec_h1 p Q

private theorem ec8799_6142_1_776 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → Not (ec8799_6142_1_19 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q) (ec8799_6142_1_187 p)) → False :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (h : Not (ec8799_6142_1_19 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q) (ec8799_6142_1_187 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 11672240) ec8799_6142_1_194 (ec8799_6142_1_536 p) (Nat.add ec8799_6142_1_571 ec8799_6142_1_590) (ec8799_6142_1_747 p (ec8799_6142_1_713 p (ec8799_6142_1_662 p (ec8799_6142_1_548 p ec8799_6142_1_394 ec8799_6142_1_469 Bool.false Bool.false (ec8799_6142_1_545 p ec8799_6142_1_389 Bool.false (nat_lit 51327) (ec8799_6142_1_544 p (ec8799_6142_1_85 p) (ec8799_6142_1_87 p) ec8799_6142_1_234 ec8799_6142_1_265 (ec8799_6142_1_541 p ec8799_6142_1_53 (ec8799_6142_1_85 p) ec8799_6142_1_213 (ec8799_6142_1_624 p)) (ec8799_6142_1_620 p) (ec8799_6142_1_600 p))) (ec8799_6142_1_545 p ec8799_6142_1_467 Bool.false (nat_lit 127) (ec8799_6142_1_660 p (ec8799_6142_1_224 p (ec8799_6142_1_191 p) (ec8799_6142_1_270 K ec_h0 ec_h1 p Q hq) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 40) ec8799_6142_1_118 (ec8799_6142_1_516 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_451 ec8799_6142_1_415) (ec8799_6142_1_187 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec8799_6142_1_191 p)) ec8799_6142_1_176 (Nat.mul (nat_lit 2) ec8799_6142_1_141) (ec8799_6142_1_601 K ec_h0 ec_h1 p Q) (ec8799_6142_1_527 K ec_h0 ec_h1 p Q (ec8799_6142_1_191 p) ec8799_6142_1_141 (nat_lit 2) (ec8799_6142_1_769 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_6142_1_191 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40)) (ec8799_6142_1_774 K ec_h0 ec_h1 p Q))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec8799_6142_1_768 K ec_h0 ec_h1 p Q ec8799_6142_1_451 ec8799_6142_1_415 Bool.true Bool.true (ec8799_6142_1_768 K ec_h0 ec_h1 p Q ec8799_6142_1_328 ec8799_6142_1_376 Bool.true Bool.false (ec8799_6142_1_767 K ec_h0 ec_h1 p Q ec8799_6142_1_313 Bool.true (nat_lit 1) (ec8799_6142_1_526 K ec_h0 ec_h1 p Q (ec8799_6142_1_187 p) (ec8799_6142_1_775 K ec_h0 ec_h1 p Q) ec8799_6142_1_173 ec8799_6142_1_183 (ec8799_6142_1_769 K ec_h0 ec_h1 p Q ec8799_6142_1_79 (ec8799_6142_1_187 p) (ec8799_6142_1_468 K ec_h0 ec_h1 p Q) (ec8799_6142_1_593 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_772 K ec_h0 ec_h1 p Q ec8799_6142_1_106 (ec8799_6142_1_775 K ec_h0 ec_h1 p Q) (ec8799_6142_1_773 K ec_h0 ec_h1 p Q) (ec8799_6142_1_771 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec8799_6142_1_775 K ec_h0 ec_h1 p Q) (ec8799_6142_1_187 p) h))) (ec8799_6142_1_767 K ec_h0 ec_h1 p Q ec8799_6142_1_362 Bool.false (nat_lit 1) (ec8799_6142_1_528 K ec_h0 ec_h1 p Q (ec8799_6142_1_775 K ec_h0 ec_h1 p Q) (ec8799_6142_1_381 K ec_h0 ec_h1 p Q) ec8799_6142_1_185 ec8799_6142_1_227 (ec8799_6142_1_769 K ec_h0 ec_h1 p Q ec8799_6142_1_106 (ec8799_6142_1_775 K ec_h0 ec_h1 p Q) (ec8799_6142_1_773 K ec_h0 ec_h1 p Q) (ec8799_6142_1_771 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec8799_6142_1_522 K ec_h0 ec_h1 p Q) (ec8799_6142_1_191 p) (ec8799_6142_1_770 K ec_h0 ec_h1 p Q) ec8799_6142_1_140 ec8799_6142_1_149 (ec8799_6142_1_772 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_6142_1_191 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40)) (ec8799_6142_1_774 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_772 K ec_h0 ec_h1 p Q ec8799_6142_1_16 (ec8799_6142_1_770 K ec_h0 ec_h1 p Q) (ec8799_6142_1_220 p) (ec8799_6142_1_606 K ec_h0 ec_h1 p Q))) (ec8799_6142_1_380 K ec_h0 ec_h1 p Q)))) (ec8799_6142_1_760 K ec_h0 ec_h1 p Q hq)))))))))) ((by decide +kernel))

private theorem ec8799_6142_1_777 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → ec8799_6142_1_19 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q) (ec8799_6142_1_187 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ @Classical.byContradiction (ec8799_6142_1_19 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q) (ec8799_6142_1_187 p)) (ec8799_6142_1_776 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_778 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q) ec8799_6142_1_18 (ec8799_6142_1_222 p) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_592 K ec_h0 ec_h1 p Q

private theorem ec8799_6142_1_781 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec8799_6142_1_486 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_491 K ec_h0 ec_h1 p Q

private theorem ec8799_6142_1_785 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec8799_6142_1_20 (ec8799_6142_1_306 K ec_h0 ec_h1 p Q) ec8799_6142_1_20 (ec8799_6142_1_306 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_329 K ec_h0 ec_h1 p Q

private theorem ec8799_6142_1_786 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_486 K ec_h0 ec_h1 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_486 K ec_h0 ec_h1 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec8799_6142_1_486 K ec_h0 ec_h1 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_492 K ec_h0 ec_h1 p Q

private theorem ec8799_6142_1_787 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q) ec8799_6142_1_47 (ec8799_6142_1_395 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_574 K ec_h0 ec_h1 p Q

private theorem ec8799_6142_1_788 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_6142_1_84 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_488 K ec_h0 ec_h1 p Q

private theorem ec8799_6142_1_790 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_485 K ec_h0 ec_h1 p Q

private theorem ec8799_6142_1_791 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_6142_1_84 d) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_6142_1_487 K ec_h0 ec_h1 p Q

private theorem ec8799_6142_1_792 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → And (ec8799_6142_1_19 ec8799_6142_1_67 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_19 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q) (ec8799_6142_1_187 p)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ @And.intro (ec8799_6142_1_19 ec8799_6142_1_67 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_19 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q) (ec8799_6142_1_187 p)) (@Classical.byContradiction (ec8799_6142_1_19 ec8799_6142_1_67 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q)) fun (h : Not (ec8799_6142_1_19 ec8799_6142_1_67 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q))) ↦ ec8799_6142_1_30 (ec8799_6142_1_779 K ec_h0 ec_h1 p Q) ec8799_6142_1_147 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_6142_1_784 K ec_h0 ec_h1 p Q) ec8799_6142_1_86 ec8799_6142_1_76 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_6142_1_784 K ec_h0 ec_h1 p Q) (ec8799_6142_1_782 K ec_h0 ec_h1 p Q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_6142_1_52 (nat_lit 0) (ec8799_6142_1_44 (ec8799_6142_1_779 K ec_h0 ec_h1 p Q) (nat_lit 1) (ec8799_6142_1_782 K ec_h0 ec_h1 p Q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec8799_6142_1_785 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec8799_6142_1_784 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec8799_6142_1_84 (ec8799_6142_1_482 K ec_h0 ec_h1 p Q) (Nat.add ec8799_6142_1_123 ec8799_6142_1_366) (ec8799_6142_1_782 K ec_h0 ec_h1 p Q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_91 ec8799_6142_1_18) (nat_lit 0) (ec8799_6142_1_788 K ec_h0 ec_h1 p Q ec8799_6142_1_18 (ec8799_6142_1_782 K ec_h0 ec_h1 p Q) (ec8799_6142_1_222 p) (ec8799_6142_1_787 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_781 K ec_h0 ec_h1 p Q) (nat_lit 0) ((by decide +kernel)) (ec8799_6142_1_786 K ec_h0 ec_h1 p Q ec8799_6142_1_123 ec8799_6142_1_366 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_6142_1_780 K ec_h0 ec_h1 p Q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_191 p) (nat_lit 0) ec8799_6142_1_99 (ec8799_6142_1_781 K ec_h0 ec_h1 p Q) (ec8799_6142_1_788 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_6142_1_191 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec8799_6142_1_778 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_63 p ec8799_6142_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1) (ec8799_6142_1_786 K ec_h0 ec_h1 p Q ec8799_6142_1_148 ec8799_6142_1_272 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_6142_1_780 K ec_h0 ec_h1 p Q) (ec8799_6142_1_789 K ec_h0 ec_h1 p Q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_6142_1_139 (nat_lit 0) (ec8799_6142_1_791 K ec_h0 ec_h1 p Q ec8799_6142_1_47 (ec8799_6142_1_789 K ec_h0 ec_h1 p Q) (ec8799_6142_1_783 K ec_h0 ec_h1 p Q) (ec8799_6142_1_790 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec8799_6142_1_780 K ec_h0 ec_h1 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe ec8799_6142_1_67 (ec8799_6142_1_789 K ec_h0 ec_h1 p Q) h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_6142_1_780 K ec_h0 ec_h1 p Q) (ec8799_6142_1_381 K ec_h0 ec_h1 p Q) (ec8799_6142_1_789 K ec_h0 ec_h1 p Q) ec8799_6142_1_184 ec8799_6142_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec8799_6142_1_780 K ec_h0 ec_h1 p Q) (ec8799_6142_1_191 p) (ec8799_6142_1_782 K ec_h0 ec_h1 p Q) ec8799_6142_1_105 ec8799_6142_1_120 (ec8799_6142_1_791 K ec_h0 ec_h1 p Q (nat_lit 1) (ec8799_6142_1_191 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec8799_6142_1_778 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_791 K ec_h0 ec_h1 p Q ec8799_6142_1_18 (ec8799_6142_1_782 K ec_h0 ec_h1 p Q) (ec8799_6142_1_222 p) (ec8799_6142_1_787 K ec_h0 ec_h1 p Q))) (ec8799_6142_1_788 K ec_h0 ec_h1 p Q ec8799_6142_1_47 (ec8799_6142_1_789 K ec_h0 ec_h1 p Q) (ec8799_6142_1_783 K ec_h0 ec_h1 p Q) (ec8799_6142_1_790 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_380 K ec_h0 ec_h1 p Q)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_6142_1_784 K ec_h0 ec_h1 p Q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_782 K ec_h0 ec_h1 p Q) (nat_lit 0) ec8799_6142_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_6142_1_784 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_35 (ec8799_6142_1_779 K ec_h0 ec_h1 p Q) (nat_lit 1) (ec8799_6142_1_782 K ec_h0 ec_h1 p Q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec8799_6142_1_785 K ec_h0 ec_h1 p Q)) ((ec8799_6142_1_241 K ec_h0 ec_h1 p Q).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec8799_6142_1_169 p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_48 K ec_h0 ec_h1 Q) (ec8799_6142_1_50 K ec_h0 ec_h1 Q))))) ((by decide +kernel))) (ec8799_6142_1_777 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_793 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → And (ec8799_6142_1_19 (ec8799_6142_1_267 K ec_h0 ec_h1 p Q) (ec8799_6142_1_188 p)) (And (ec8799_6142_1_19 ec8799_6142_1_67 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_19 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q) (ec8799_6142_1_187 p))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ ec8799_6142_1_766 K ec_h0 ec_h1 p Q hq (ec8799_6142_1_792 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_794 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → And (@LT.lt Nat instLTNat ec8799_6142_1_32 (ec8799_6142_1_169 p)) (And (ec8799_6142_1_19 (ec8799_6142_1_267 K ec_h0 ec_h1 p Q) (ec8799_6142_1_188 p)) (And (ec8799_6142_1_19 ec8799_6142_1_67 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_19 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q) (ec8799_6142_1_187 p)))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ↦ @And.intro (@LT.lt Nat instLTNat ec8799_6142_1_32 (ec8799_6142_1_169 p)) (And (ec8799_6142_1_19 (ec8799_6142_1_267 K ec_h0 ec_h1 p Q) (ec8799_6142_1_188 p)) (And (ec8799_6142_1_19 ec8799_6142_1_67 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_19 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q) (ec8799_6142_1_187 p)))) (@Classical.byContradiction (@LT.lt Nat instLTNat ec8799_6142_1_32 (ec8799_6142_1_169 p)) fun (h : Not (@LT.lt Nat instLTNat ec8799_6142_1_32 (ec8799_6142_1_169 p))) ↦ ec8799_6142_1_30 (ec8799_6142_1_216 p) ec8799_6142_1_147 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_6142_1_257 p) ec8799_6142_1_86 ec8799_6142_1_76 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_6142_1_257 p) (ec8799_6142_1_189 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_6142_1_52 (nat_lit 0) (ec8799_6142_1_44 (ec8799_6142_1_216 p) (nat_lit 1) (ec8799_6142_1_189 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec8799_6142_1_254 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec8799_6142_1_257 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (ec8799_6142_1_189 p) (ec8799_6142_1_193 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec8799_6142_1_193 p) (ec8799_6142_1_189 p) (ec8799_6142_1_94 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (ec8799_6142_1_193 p) ec8799_6142_1_92 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLt ec8799_6142_1_32 (ec8799_6142_1_169 p) h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec8799_6142_1_92 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec8799_6142_1_92 ec8799_6142_1_62 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec8799_6142_1_32)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_6142_1_257 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_189 p) (nat_lit 0) ec8799_6142_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_6142_1_257 p)) (ec8799_6142_1_35 (ec8799_6142_1_216 p) (nat_lit 1) (ec8799_6142_1_189 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec8799_6142_1_254 p)) (ec8799_6142_1_269 K ec_h0 ec_h1 p Q hq))) ((by decide +kernel))) (ec8799_6142_1_793 K ec_h0 ec_h1 p Q hq)

private theorem ec8799_6142_1_795 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → ∀ (u : Nat), @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u → And (ec8799_6142_1_103 (ec8799_6142_1_26 u)) (And (@LT.lt Nat instLTNat ec8799_6142_1_32 (ec8799_6142_1_169 p)) (And (ec8799_6142_1_19 (ec8799_6142_1_267 K ec_h0 ec_h1 p Q) (ec8799_6142_1_188 p)) (And (ec8799_6142_1_19 ec8799_6142_1_67 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_19 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q) (ec8799_6142_1_187 p))))) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (hq : And (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (u : Nat) (hu : @LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) u) ↦ @And.intro (ec8799_6142_1_103 (ec8799_6142_1_26 u)) (And (@LT.lt Nat instLTNat ec8799_6142_1_32 (ec8799_6142_1_169 p)) (And (ec8799_6142_1_19 (ec8799_6142_1_267 K ec_h0 ec_h1 p Q) (ec8799_6142_1_188 p)) (And (ec8799_6142_1_19 ec8799_6142_1_67 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_19 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q) (ec8799_6142_1_187 p))))) (@Classical.byContradiction (ec8799_6142_1_103 (ec8799_6142_1_26 u)) fun (h : Not (ec8799_6142_1_103 (ec8799_6142_1_26 u))) ↦ ec8799_6142_1_30 (ec8799_6142_1_221 p) ec8799_6142_1_147 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_6142_1_252 p) ec8799_6142_1_86 ec8799_6142_1_76 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec8799_6142_1_252 p) (ec8799_6142_1_190 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_6142_1_52 (nat_lit 0) (ec8799_6142_1_44 (ec8799_6142_1_221 p) (nat_lit 1) (ec8799_6142_1_190 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec8799_6142_1_256 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec8799_6142_1_252 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (ec8799_6142_1_190 p) (ec8799_6142_1_192 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_368 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (ec8799_6142_1_192 p) (ec8799_6142_1_26 u) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_179 p u hu) (ec8799_6142_1_70 (ec8799_6142_1_26 u) h)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_6142_1_252 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_190 p) (nat_lit 0) ec8799_6142_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_6142_1_252 p)) (ec8799_6142_1_35 (ec8799_6142_1_221 p) (nat_lit 1) (ec8799_6142_1_190 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec8799_6142_1_256 p)) (ec8799_6142_1_271 K ec_h0 ec_h1 p Q hq))) ((by decide +kernel))) (ec8799_6142_1_794 K ec_h0 ec_h1 p Q hq)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma basic_bounds_q846_oai (hq : Q.C ≤ p.B ∧ Q.c ≤ p.B) {u : ℕ} (hu : p.B ^ 500 ≤ u) :
    0 < p.V ∧ 0 < (u : ℝ) ∧ 0 < p.r ∧
    p.r * Q.c ≤ (p.B : ℝ) ^ 402 ∧ 0 ≤ height Q p ∧ height Q p ≤ (p.B : ℝ) ^ 403 := by
  exact (by rename_i ec_h0 ec_h1; exact (@And.intro (ec8799_6142_1_103 (ec8799_6142_1_242 p)) (And (ec8799_6142_1_103 (ec8799_6142_1_26 u)) (And (@LT.lt Nat instLTNat ec8799_6142_1_32 (ec8799_6142_1_169 p)) (And (ec8799_6142_1_19 (ec8799_6142_1_267 K ec_h0 ec_h1 p Q) (ec8799_6142_1_188 p)) (And (ec8799_6142_1_19 ec8799_6142_1_67 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q)) (ec8799_6142_1_19 (ec8799_6142_1_388 K ec_h0 ec_h1 p Q) (ec8799_6142_1_187 p)))))) (@Classical.byContradiction (ec8799_6142_1_103 (ec8799_6142_1_242 p)) fun (h : Not (ec8799_6142_1_103 (ec8799_6142_1_242 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 8) ec8799_6142_1_54 (ec8799_6142_1_290 p) (Nat.add ec8799_6142_1_121 ec8799_6142_1_218) (ec8799_6142_1_342 p ec8799_6142_1_121 ec8799_6142_1_218 Bool.false Bool.true (ec8799_6142_1_339 p (ec8799_6142_1_38 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec8799_6142_1_110 (nat_lit 0) (ec8799_6142_1_332 p ec8799_6142_1_7 (ec8799_6142_1_38 p) (ec8799_6142_1_214 p) (ec8799_6142_1_334 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec8799_6142_1_330 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_38 p) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_38 p)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_143 p) (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_38 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_143 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec8799_6142_1_38 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_250 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4004) ec8799_6142_1_37 (ec8799_6142_1_344 p) (Nat.add ec8799_6142_1_132 ec8799_6142_1_167) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_250 p) (nat_lit 0) (ec8799_6142_1_59 ec8799_6142_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec8799_6142_1_367 p)) (ec8799_6142_1_370 p ec8799_6142_1_15 (ec8799_6142_1_250 p) (ec8799_6142_1_113 p) (ec8799_6142_1_374 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec8799_6142_1_367 p) ec8799_6142_1_132 ec8799_6142_1_167 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec8799_6142_1_367 p) ec8799_6142_1_100 Bool.true (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_6142_1_367 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_41 p) (nat_lit 0) ec8799_6142_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_6142_1_367 p)) (ec8799_6142_1_371 p (nat_lit 1) (ec8799_6142_1_41 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec8799_6142_1_494 p)) (ec8799_6142_1_599 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec8799_6142_1_367 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec8799_6142_1_41 p)) (ec8799_6142_1_250 p) ec8799_6142_1_108 ec8799_6142_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec8799_6142_1_367 p) (ec8799_6142_1_41 p) ec8799_6142_1_81 (nat_lit 1000) (ec8799_6142_1_370 p (nat_lit 1) (ec8799_6142_1_41 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec8799_6142_1_494 p))) (ec8799_6142_1_371 p ec8799_6142_1_15 (ec8799_6142_1_250 p) (ec8799_6142_1_113 p) (ec8799_6142_1_374 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec8799_6142_1_250 p) (ec8799_6142_1_41 p) Bool.false (nat_lit 1000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec8799_6142_1_170 (ec8799_6142_1_41 p) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))))))) (ec8799_6142_1_14 p).2)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_143 p) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_143 p)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec8799_6142_1_143 p) ec8799_6142_1_42 ((by decide +kernel))).2.1 (ec8799_6142_1_70 (ec8799_6142_1_242 p) h)))))) (ec8799_6142_1_342 p ec8799_6142_1_104 ec8799_6142_1_160 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec8799_6142_1_330 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_192 p) (nat_lit 0) ec8799_6142_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec8799_6142_1_330 p)) (ec8799_6142_1_331 p (nat_lit 1) (ec8799_6142_1_192 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec8799_6142_1_476 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec8799_6142_1_190 p) (ec8799_6142_1_192 p) (ec8799_6142_1_271 K ec_h0 ec_h1 p Q hq) (ec8799_6142_1_368 p))) (ec8799_6142_1_339 p (ec8799_6142_1_192 p) (ec8799_6142_1_38 p) ec8799_6142_1_72 ec8799_6142_1_96 (ec8799_6142_1_332 p (nat_lit 1) (ec8799_6142_1_192 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec8799_6142_1_476 p)) (ec8799_6142_1_331 p ec8799_6142_1_7 (ec8799_6142_1_38 p) (ec8799_6142_1_214 p) (ec8799_6142_1_334 p)) (ec8799_6142_1_179 p (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec8799_6142_1_14 p).1)))) ((by decide +kernel))) (ec8799_6142_1_795 K ec_h0 ec_h1 p Q hq u hu)))

end Bits.Build

/-! ### Construction -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.basic_bounds_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.basic_bounds_q846_oai
