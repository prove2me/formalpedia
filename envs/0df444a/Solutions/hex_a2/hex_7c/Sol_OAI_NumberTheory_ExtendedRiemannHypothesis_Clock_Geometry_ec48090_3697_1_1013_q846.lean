-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.ec48090_3697_1_1013_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:56:31.217579+00:00
-- url     : https://prove2.me/submissions/99268a87-a9c5-41f7-8711-0fb75cea6fba

import Lean
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.UnitInterval
import Definitions.hex_cb.hex_b7.Def_OAIQ846ER020
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035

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

theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..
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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Peel
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Peel profile and fast-step inequality

The profile `h = 10 max(ell, 0)` guarantees end reads and is held on the letter
body. In Peel, if the source and destination times are separated, we need a bound
on `h` at the destination by a multiple of the length of the momentum move.
This follows directly from linear separation in clock coordinates — even for
the tail bins which are timestamped at the endpoints of our time interval.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params} {c : Frame p} (g : Grid c)

variable {u : Plane → ℝ}

private theorem ec48090_2907_1_8 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2

private theorem ec48090_2907_1_11 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec48090_2907_1_8 p).2

private theorem ec48090_2907_1_33 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec48090_2907_1_20) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec48090_2907_1_20 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec48090_2907_1_20

private theorem ec48090_2907_1_55 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec48090_2907_1_57 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec48090_2907_1_24)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ec48090_2907_1_24) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec48090_2907_1_24

private theorem ec48090_2907_1_65 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_21 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_21 p) → @LT.lt Real Real.instLT (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48090_2907_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48090_2907_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_21 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_21 p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_21 p) → @LE.le Real Real.instLE (ec48090_2907_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_21 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_21 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

private theorem ec48090_2907_1_72 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec48090_2907_1_20) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec48090_2907_1_20 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec48090_2907_1_78 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_2907_1_30)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_2907_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_2907_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48090_2907_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_2907_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_2907_1_30 ((by decide +kernel))

private theorem ec48090_2907_1_84 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_29 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_2907_1_29 p) ec48090_2907_1_24)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_2907_1_29 p) ec48090_2907_1_24)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48090_2907_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_29 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_29 p) → @LE.le Real Real.instLE (ec48090_2907_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_2907_1_29 p) ec48090_2907_1_24) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec48090_2907_1_29 p) ec48090_2907_1_24 ((by decide +kernel))).2

private theorem ec48090_2907_1_104 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_82 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_2907_1_82 p) ec48090_2907_1_26)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_2907_1_82 p) ec48090_2907_1_26)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48090_2907_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_82 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_82 p) → @LE.le Real Real.instLE (ec48090_2907_1_82 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_2907_1_82 p) ec48090_2907_1_26) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec48090_2907_1_82 p) ec48090_2907_1_26 ((by decide +kernel))).2

private theorem ec48090_2907_1_106 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec48090_2907_1_94 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec48090_2907_1_94 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec48090_2907_1_8 p).1

private theorem ec48090_2907_1_109 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec48090_2907_1_87 (ec48090_2907_1_25 p)) (ec48090_2907_1_25 p) Bool.false (nat_lit 1000) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48090_2907_1_87 (ec48090_2907_1_25 p) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

private theorem ec48090_2907_1_113 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_31 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102

private theorem ec48090_2907_1_115 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102 ec48090_2907_1_31 ec48090_2907_1_102 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102

private theorem ec48090_2907_1_116 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_31 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102

private theorem ec48090_2907_1_138 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p) ec48090_2907_1_27 (ec48090_2907_1_129 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p)

private theorem ec48090_2907_1_139 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_27 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p)

private theorem ec48090_2907_1_142 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_27 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p)

private theorem ec48090_2907_1_144 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_141 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48090_2907_1_141 p)

private theorem ec48090_2907_1_145 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_141 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48090_2907_1_141 p)

private theorem ec48090_2907_1_161 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_141 p) ec48090_2907_1_64 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_141 p) (Nat.mul (Nat.succ n) ec48090_2907_1_64) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48090_2907_1_141 p) ec48090_2907_1_64

private theorem ec48090_2907_1_164 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_92 p) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_92 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_92 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_92 p) → @LE.le Real Real.instLE (ec48090_2907_1_92 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_126 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_126 P))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)).2.2.2.2.2

private theorem ec48090_2907_1_183 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LT.lt Real Real.instLT (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LE.le Real Real.instLE (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_126 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_126 P)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)

private theorem ec48090_2907_1_185 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LE.le Real Real.instLE (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_126 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_126 P)))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (ec48090_2907_1_183 p P).2.2.2.2

private theorem ec48090_2907_1_197 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102 ec48090_2907_1_4 ec48090_2907_1_73 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102 ec48090_2907_1_4 ec48090_2907_1_56 ec48090_2907_1_73 ec48090_2907_1_115

private theorem ec48090_2907_1_199 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_141 p) ec48090_2907_1_79 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_141 p) ec48090_2907_1_93 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_141 p) (Nat.add ec48090_2907_1_79 ec48090_2907_1_93) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48090_2907_1_141 p) ec48090_2907_1_79 ec48090_2907_1_93

private theorem ec48090_2907_1_211 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec48090_2907_1_88 (ec48090_2907_1_170 p P)) (ec48090_2907_1_170 p P) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48090_2907_1_88 (ec48090_2907_1_170 p P) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec48090_2907_1_237 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_110 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_27 ec48090_2907_1_10) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_2907_1_142 p ec48090_2907_1_10 (ec48090_2907_1_110 p) (ec48090_2907_1_70 p) (ec48090_2907_1_138 p)

private theorem ec48090_2907_1_238 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p) ec48090_2907_1_10 (ec48090_2907_1_70 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p) ec48090_2907_1_10 (ec48090_2907_1_110 p) (ec48090_2907_1_70 p) (ec48090_2907_1_138 p)

private theorem ec48090_2907_1_254 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P) ec48090_2907_1_23 (ec48090_2907_1_250 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P)

private theorem ec48090_2907_1_256 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_23 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P)

private theorem ec48090_2907_1_257 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_23 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P)

private theorem ec48090_2907_1_278 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p)) (ec48090_2907_1_25 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_27 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_2907_1_139 p (nat_lit 1) (ec48090_2907_1_25 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec48090_2907_1_238 p)

private theorem ec48090_2907_1_304 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P) ec48090_2907_1_7 (ec48090_2907_1_177 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P) ec48090_2907_1_7 (ec48090_2907_1_212 p P) (ec48090_2907_1_177 p P) (ec48090_2907_1_254 p P)

private theorem ec48090_2907_1_308 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_141 p) (Nat.add ec48090_2907_1_63 ec48090_2907_1_60) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48090_2907_1_141 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec48090_2907_1_25 p)) (ec48090_2907_1_110 p) ec48090_2907_1_63 ec48090_2907_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48090_2907_1_141 p) (ec48090_2907_1_25 p) ec48090_2907_1_53 (nat_lit 1000) (ec48090_2907_1_142 p (nat_lit 1) (ec48090_2907_1_25 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec48090_2907_1_238 p))) (ec48090_2907_1_139 p ec48090_2907_1_10 (ec48090_2907_1_110 p) (ec48090_2907_1_70 p) (ec48090_2907_1_138 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec48090_2907_1_110 p) (ec48090_2907_1_25 p) Bool.false (nat_lit 1000) (nat_lit 0) (ec48090_2907_1_109 p))

private theorem ec48090_2907_1_315 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_2907_1_56 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec48090_2907_1_31 ec48090_2907_1_102 (Nat.add ec48090_2907_1_76 ec48090_2907_1_89) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_2907_1_56 (nat_lit 0) (ec48090_2907_1_38 ec48090_2907_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec48090_2907_1_111) (ec48090_2907_1_116 ec48090_2907_1_4 ec48090_2907_1_56 ec48090_2907_1_73 ec48090_2907_1_115) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48090_2907_1_111 ec48090_2907_1_76 ec48090_2907_1_89 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48090_2907_1_111 ec48090_2907_1_58 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48090_2907_1_111 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_2907_1_39 (nat_lit 0) ec48090_2907_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec48090_2907_1_111) (ec48090_2907_1_113 (nat_lit 1) ec48090_2907_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec48090_2907_1_197) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48090_2907_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec48090_2907_1_39) ec48090_2907_1_56 ec48090_2907_1_62 ec48090_2907_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48090_2907_1_111 ec48090_2907_1_39 ec48090_2907_1_48 (nat_lit 1000000) (ec48090_2907_1_116 (nat_lit 1) ec48090_2907_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec48090_2907_1_197)) (ec48090_2907_1_113 ec48090_2907_1_4 ec48090_2907_1_56 ec48090_2907_1_73 ec48090_2907_1_115) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec48090_2907_1_56 ec48090_2907_1_39 Bool.false (nat_lit 1000000) (nat_lit 0) ec48090_2907_1_33)))

private theorem ec48090_2907_1_316 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_25 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_2907_1_56 (ec48090_2907_1_25 p) ec48090_2907_1_315 (ec48090_2907_1_72 p)

private theorem ec48090_2907_1_322 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_99 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_98 p) (ec48090_2907_1_99 p) ((ec48090_2907_1_84 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_25 p) (ec48090_2907_1_29 p) (ec48090_2907_1_316 p) (ec48090_2907_1_55 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec48090_2907_1_99 p) (ec48090_2907_1_98 p) (ec48090_2907_1_57 p))

private theorem ec48090_2907_1_327 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_131 (ec48090_2907_1_326 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)

private theorem ec48090_2907_1_328 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 54734224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 54734224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 54734224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)

private theorem ec48090_2907_1_329 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 54734224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 54734224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 54734224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)

private theorem ec48090_2907_1_330 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 54734224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 54734224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 54734224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)

private theorem ec48090_2907_1_332 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48090_2907_1_331 p P)

private theorem ec48090_2907_1_333 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48090_2907_1_331 p P)

private theorem ec48090_2907_1_334 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48090_2907_1_331 p P)

private theorem ec48090_2907_1_335 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48090_2907_1_331 p P)

private theorem ec48090_2907_1_336 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48090_2907_1_331 p P)

private theorem ec48090_2907_1_337 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48090_2907_1_331 p P)

private theorem ec48090_2907_1_338 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48090_2907_1_331 p P)

private theorem ec48090_2907_1_339 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48090_2907_1_331 p P)

private theorem ec48090_2907_1_340 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48090_2907_1_331 p P)

private theorem ec48090_2907_1_341 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48090_2907_1_331 p P)

private theorem ec48090_2907_1_343 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_15) ec48090_2907_1_162 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48090_2907_1_15)) (Nat.mul n ec48090_2907_1_162) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_339 p P ec48090_2907_1_15 ec48090_2907_1_162

private theorem ec48090_2907_1_344 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_16) ec48090_2907_1_175 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48090_2907_1_16)) (Nat.mul n ec48090_2907_1_175) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_339 p P ec48090_2907_1_16 ec48090_2907_1_175

private theorem ec48090_2907_1_347 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_110 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p) ec48090_2907_1_117 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_110 p) (nat_lit 0) ec48090_2907_1_67 (ec48090_2907_1_144 p) (ec48090_2907_1_237 p) (nat_lit 0) ((by decide +kernel)) (ec48090_2907_1_199 p Bool.true Bool.false (ec48090_2907_1_161 p Bool.true (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48090_2907_1_141 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_25 p) (nat_lit 0) ec48090_2907_1_45 (ec48090_2907_1_145 p) (ec48090_2907_1_278 p) (ec48090_2907_1_316 p))) (ec48090_2907_1_308 p))

private theorem ec48090_2907_1_348 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_21 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec48090_2907_1_65 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_99 p) (ec48090_2907_1_21 p) (ec48090_2907_1_322 p) (ec48090_2907_1_106 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_110 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec48090_2907_1_347 p) (ec48090_2907_1_11 p))

private theorem ec48090_2907_1_349 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_130 (ec48090_2907_1_325 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_130 (ec48090_2907_1_103 p) (ec48090_2907_1_325 p P) (ec48090_2907_1_327 p P)

private theorem ec48090_2907_1_350 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_128 (ec48090_2907_1_323 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_128 (ec48090_2907_1_51 p) (ec48090_2907_1_323 p P) (ec48090_2907_1_349 p P)

private theorem ec48090_2907_1_351 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_51 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_128) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_128 (ec48090_2907_1_51 p) (ec48090_2907_1_323 p P) (ec48090_2907_1_349 p P)

private theorem ec48090_2907_1_352 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_127 (ec48090_2907_1_321 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_127 ec48090_2907_1_71 (ec48090_2907_1_321 p P) (ec48090_2907_1_350 p P)

private theorem ec48090_2907_1_353 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_14 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_125) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_125 (ec48090_2907_1_14 p) (ec48090_2907_1_319 p P) (ec48090_2907_1_352 p P)

private theorem ec48090_2907_1_354 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_125 (ec48090_2907_1_319 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_125 (ec48090_2907_1_14 p) (ec48090_2907_1_319 p P) (ec48090_2907_1_352 p P)

private theorem ec48090_2907_1_355 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_14 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_125) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_125 (ec48090_2907_1_14 p) (ec48090_2907_1_319 p P) (ec48090_2907_1_352 p P)

private theorem ec48090_2907_1_356 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec48090_2907_1_14 p)) (Nat.mul (nat_lit 3) ec48090_2907_1_207) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_335 p P (ec48090_2907_1_14 p) ec48090_2907_1_207 (nat_lit 3) (ec48090_2907_1_355 p P)

private theorem ec48090_2907_1_357 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_124 (ec48090_2907_1_317 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_124 (ec48090_2907_1_47 p) (ec48090_2907_1_317 p P) (ec48090_2907_1_354 p P)

private theorem ec48090_2907_1_358 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_47 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_124) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_124 (ec48090_2907_1_47 p) (ec48090_2907_1_317 p P) (ec48090_2907_1_354 p P)

private theorem ec48090_2907_1_359 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_47 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_124) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_124 (ec48090_2907_1_47 p) (ec48090_2907_1_317 p P) (ec48090_2907_1_354 p P)

private theorem ec48090_2907_1_360 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_14 p)) ec48090_2907_1_206 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_47 p) (ec48090_2907_1_14 p))) (Nat.add ec48090_2907_1_205 ec48090_2907_1_206) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_336 p P (ec48090_2907_1_47 p) (ec48090_2907_1_14 p) ec48090_2907_1_205 ec48090_2907_1_206 (ec48090_2907_1_359 p P)

private theorem ec48090_2907_1_361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_95 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_122) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_122 (ec48090_2907_1_95 p) (ec48090_2907_1_314 p P) (ec48090_2907_1_357 p P)

private theorem ec48090_2907_1_362 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_122 (ec48090_2907_1_314 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_122 (ec48090_2907_1_95 p) (ec48090_2907_1_314 p P) (ec48090_2907_1_357 p P)

private theorem ec48090_2907_1_363 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_95 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_122) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_122 (ec48090_2907_1_95 p) (ec48090_2907_1_314 p P) (ec48090_2907_1_357 p P)

private theorem ec48090_2907_1_364 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec48090_2907_1_71 (ec48090_2907_1_51 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_210 ec48090_2907_1_214) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_333 p P ec48090_2907_1_71 (ec48090_2907_1_51 p) ec48090_2907_1_210 ec48090_2907_1_214 (ec48090_2907_1_330 p P ec48090_2907_1_127 ec48090_2907_1_71 (ec48090_2907_1_321 p P) (ec48090_2907_1_350 p P)) (ec48090_2907_1_328 p P ec48090_2907_1_128 (ec48090_2907_1_51 p) (ec48090_2907_1_323 p P) (ec48090_2907_1_349 p P))

private theorem ec48090_2907_1_365 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec48090_2907_1_14 p)) ec48090_2907_1_208 → @Eq Real (ec48090_2907_1_95 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec48090_2907_1_14 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_202 ec48090_2907_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_340 p P (ec48090_2907_1_95 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec48090_2907_1_14 p)) ec48090_2907_1_202 ec48090_2907_1_208 (ec48090_2907_1_361 p P)

private theorem ec48090_2907_1_366 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (ec48090_2907_1_152 P) ec48090_2907_1_187 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_95 p) (ec48090_2907_1_152 P)) (Nat.add ec48090_2907_1_203 ec48090_2907_1_187) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_341 p P (ec48090_2907_1_95 p) (ec48090_2907_1_152 P) ec48090_2907_1_203 ec48090_2907_1_187 (ec48090_2907_1_363 p P)

private theorem ec48090_2907_1_367 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_210 ec48090_2907_1_214) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_364 p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec48090_2907_1_56 (ec48090_2907_1_25 p) (ec48090_2907_1_72 p) ec48090_2907_1_315)

private theorem ec48090_2907_1_368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_121 (ec48090_2907_1_313 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_121 (ec48090_2907_1_173 p P) (ec48090_2907_1_313 p P) (ec48090_2907_1_362 p P)

private theorem ec48090_2907_1_369 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_173 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_121) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_121 (ec48090_2907_1_173 p P) (ec48090_2907_1_313 p P) (ec48090_2907_1_362 p P)

private theorem ec48090_2907_1_370 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_173 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_121) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_121 (ec48090_2907_1_173 p P) (ec48090_2907_1_313 p P) (ec48090_2907_1_362 p P)

private theorem ec48090_2907_1_371 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec48090_2907_1_103 p) (ec48090_2907_1_47 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_217 ec48090_2907_1_204) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_333 p P (ec48090_2907_1_103 p) (ec48090_2907_1_47 p) ec48090_2907_1_217 ec48090_2907_1_204 (ec48090_2907_1_330 p P ec48090_2907_1_130 (ec48090_2907_1_103 p) (ec48090_2907_1_325 p P) (ec48090_2907_1_327 p P)) (ec48090_2907_1_358 p P)

private theorem ec48090_2907_1_372 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 240455)) ec48090_2907_1_265) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_265 Bool.false (nat_lit 240455) (ec48090_2907_1_367 p P)

private theorem ec48090_2907_1_373 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) ec48090_2907_1_19 ec48090_2907_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_173 p P) ec48090_2907_1_19) (Nat.add ec48090_2907_1_200 ec48090_2907_1_160) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_341 p P (ec48090_2907_1_173 p P) ec48090_2907_1_19 ec48090_2907_1_200 ec48090_2907_1_160 (ec48090_2907_1_370 p P)

private theorem ec48090_2907_1_374 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_95 p) (ec48090_2907_1_152 P)) ec48090_2907_1_247 → @Eq Real (ec48090_2907_1_173 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_95 p) (ec48090_2907_1_152 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_201 ec48090_2907_1_247) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_340 p P (ec48090_2907_1_173 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_95 p) (ec48090_2907_1_152 P)) ec48090_2907_1_201 ec48090_2907_1_247 (ec48090_2907_1_369 p P)

private theorem ec48090_2907_1_375 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_85 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_120) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_120 (ec48090_2907_1_85 p) (ec48090_2907_1_312 p P) (ec48090_2907_1_368 p P)

private theorem ec48090_2907_1_376 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_120 (ec48090_2907_1_312 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_120 (ec48090_2907_1_85 p) (ec48090_2907_1_312 p P) (ec48090_2907_1_368 p P)

private theorem ec48090_2907_1_377 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_85 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_120) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_120 (ec48090_2907_1_85 p) (ec48090_2907_1_312 p P) (ec48090_2907_1_368 p P)

private theorem ec48090_2907_1_378 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_217 ec48090_2907_1_204) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_371 p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec48090_2907_1_99 p) (ec48090_2907_1_21 p) (ec48090_2907_1_106 p) (ec48090_2907_1_322 p))

private theorem ec48090_2907_1_379 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_291 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_267 ec48090_2907_1_291) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_267 ec48090_2907_1_291 Bool.false Bool.false (ec48090_2907_1_372 p P)

private theorem ec48090_2907_1_380 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec48090_2907_1_85 p))) (Nat.mul (nat_lit 60) ec48090_2907_1_194) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_339 p P (ec48090_2907_1_85 p) ec48090_2907_1_194 (nat_lit 60) (ec48090_2907_1_375 p P)

private theorem ec48090_2907_1_381 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 479)) ec48090_2907_1_264) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_264 Bool.false (nat_lit 479) (ec48090_2907_1_378 p P)

private theorem ec48090_2907_1_382 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_49 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_114) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_114 (ec48090_2907_1_49 p) (ec48090_2907_1_310 p P) (ec48090_2907_1_376 p P)

private theorem ec48090_2907_1_383 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_49 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_114) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_114 (ec48090_2907_1_49 p) (ec48090_2907_1_310 p P) (ec48090_2907_1_376 p P)

private theorem ec48090_2907_1_384 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_114 (ec48090_2907_1_310 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_114 (ec48090_2907_1_49 p) (ec48090_2907_1_310 p P) (ec48090_2907_1_376 p P)

private theorem ec48090_2907_1_385 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (ec48090_2907_1_118 p) ec48090_2907_1_184 → @Eq Real (ec48090_2907_1_118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec48090_2907_1_85 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_198 ec48090_2907_1_184) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec48090_2907_1_85 p)) (ec48090_2907_1_118 p) ec48090_2907_1_198 ec48090_2907_1_184 (ec48090_2907_1_380 p P)

private theorem ec48090_2907_1_386 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_284 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_266 ec48090_2907_1_284) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_266 ec48090_2907_1_284 Bool.false Bool.false (ec48090_2907_1_381 p P)

private theorem ec48090_2907_1_387 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec48090_2907_1_49 p))) (Nat.mul (nat_lit 500) ec48090_2907_1_191) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_339 p P (ec48090_2907_1_49 p) ec48090_2907_1_191 (nat_lit 500) (ec48090_2907_1_383 p P)

private theorem ec48090_2907_1_388 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_108 (ec48090_2907_1_307 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_108 (ec48090_2907_1_101 p) (ec48090_2907_1_307 p P) (ec48090_2907_1_384 p P)

private theorem ec48090_2907_1_389 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_101 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_108) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_108 (ec48090_2907_1_101 p) (ec48090_2907_1_307 p P) (ec48090_2907_1_384 p P)

private theorem ec48090_2907_1_390 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_101 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_108) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_108 (ec48090_2907_1_101 p) (ec48090_2907_1_307 p P) (ec48090_2907_1_384 p P)

private theorem ec48090_2907_1_391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (ec48090_2907_1_101 p) ec48090_2907_1_188 → @Eq Real (ec48090_2907_1_101 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec48090_2907_1_49 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_195 ec48090_2907_1_188) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec48090_2907_1_49 p)) (ec48090_2907_1_101 p) ec48090_2907_1_195 ec48090_2907_1_188 (ec48090_2907_1_387 p P)

private theorem ec48090_2907_1_392 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (ec48090_2907_1_103 p) ec48090_2907_1_218 → @Eq Real (ec48090_2907_1_103 p) (ec48090_2907_1_101 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_189 ec48090_2907_1_218) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P (ec48090_2907_1_101 p) (ec48090_2907_1_103 p) ec48090_2907_1_189 ec48090_2907_1_218 (ec48090_2907_1_390 p P)

private theorem ec48090_2907_1_393 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_152 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_107) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_107 (ec48090_2907_1_152 P) (ec48090_2907_1_301 p P) (ec48090_2907_1_388 p P)

private theorem ec48090_2907_1_394 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_107 (ec48090_2907_1_301 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_107 (ec48090_2907_1_152 P) (ec48090_2907_1_301 p P) (ec48090_2907_1_388 p P)

private theorem ec48090_2907_1_395 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_152 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_107) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_107 (ec48090_2907_1_152 P) (ec48090_2907_1_301 p P) (ec48090_2907_1_388 p P)

private theorem ec48090_2907_1_396 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_47 p) (ec48090_2907_1_14 p))) (Nat.add ec48090_2907_1_205 ec48090_2907_1_206) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_360 p P (ec48090_2907_1_353 p P)

private theorem ec48090_2907_1_397 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (ec48090_2907_1_85 p) ec48090_2907_1_196 → @Eq Real (ec48090_2907_1_85 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_47 p) (ec48090_2907_1_14 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_262 ec48090_2907_1_196) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_47 p) (ec48090_2907_1_14 p)) (ec48090_2907_1_85 p) ec48090_2907_1_262 ec48090_2907_1_196 (ec48090_2907_1_396 p P)

private theorem ec48090_2907_1_398 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_105) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_105 (ec48090_2907_1_118 p) (ec48090_2907_1_299 p P) (ec48090_2907_1_394 p P)

private theorem ec48090_2907_1_399 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_105) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_105 (ec48090_2907_1_118 p) (ec48090_2907_1_299 p P) (ec48090_2907_1_394 p P)

private theorem ec48090_2907_1_400 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_105 (ec48090_2907_1_299 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_105 (ec48090_2907_1_118 p) (ec48090_2907_1_299 p P) (ec48090_2907_1_394 p P)

private theorem ec48090_2907_1_401 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_152 P)) ec48090_2907_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_118 p) (ec48090_2907_1_152 P))) (Nat.add ec48090_2907_1_182 ec48090_2907_1_186) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_336 p P (ec48090_2907_1_118 p) (ec48090_2907_1_152 P) ec48090_2907_1_182 ec48090_2907_1_186 (ec48090_2907_1_398 p P)

private theorem ec48090_2907_1_402 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_2907_1_103 p) (ec48090_2907_1_101 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_189 ec48090_2907_1_218) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_392 p P (ec48090_2907_1_328 p P ec48090_2907_1_130 (ec48090_2907_1_103 p) (ec48090_2907_1_325 p P) (ec48090_2907_1_327 p P))

private theorem ec48090_2907_1_403 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_189 ec48090_2907_1_218) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_402 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec48090_2907_1_99 p) (ec48090_2907_1_98 p) (ec48090_2907_1_57 p))

private theorem ec48090_2907_1_404 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_100 (ec48090_2907_1_292 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_100 (ec48090_2907_1_193 p P) (ec48090_2907_1_292 p P) (ec48090_2907_1_400 p P)

private theorem ec48090_2907_1_405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_193 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_100) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_100 (ec48090_2907_1_193 p P) (ec48090_2907_1_292 p P) (ec48090_2907_1_400 p P)

private theorem ec48090_2907_1_406 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_193 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_100) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_100 (ec48090_2907_1_193 p P) (ec48090_2907_1_292 p P) (ec48090_2907_1_400 p P)

private theorem ec48090_2907_1_407 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_2907_1_95 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec48090_2907_1_14 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_202 ec48090_2907_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_365 p P (ec48090_2907_1_356 p P)

private theorem ec48090_2907_1_408 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_202 ec48090_2907_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_407 p P (ec48090_2907_1_78 p).2.2.1

private theorem ec48090_2907_1_409 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec48090_2907_1_51 p) (ec48090_2907_1_49 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_213 ec48090_2907_1_192) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_333 p P (ec48090_2907_1_51 p) (ec48090_2907_1_49 p) ec48090_2907_1_213 ec48090_2907_1_192 (ec48090_2907_1_351 p P) (ec48090_2907_1_382 p P)

private theorem ec48090_2907_1_410 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_213 ec48090_2907_1_192) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_409 p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec48090_2907_1_25 p) (ec48090_2907_1_29 p) (ec48090_2907_1_55 p) (ec48090_2907_1_316 p))

private theorem ec48090_2907_1_411 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 479)) ec48090_2907_1_251) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_251 Bool.false (nat_lit 479) (ec48090_2907_1_403 p P)

private theorem ec48090_2907_1_412 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (ec48090_2907_1_216 p P) ec48090_2907_1_147 → @LT.lt Real Real.instLT (ec48090_2907_1_193 p P) (ec48090_2907_1_216 p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_178 ec48090_2907_1_147) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_334 p P (ec48090_2907_1_193 p P) (ec48090_2907_1_216 p P) ec48090_2907_1_178 ec48090_2907_1_147 (ec48090_2907_1_406 p P)

private theorem ec48090_2907_1_413 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_97 (ec48090_2907_1_290 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_97 ec48090_2907_1_16 (ec48090_2907_1_290 p P) (ec48090_2907_1_404 p P)

private theorem ec48090_2907_1_414 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) ec48090_2907_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_97) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_97 ec48090_2907_1_16 (ec48090_2907_1_290 p P) (ec48090_2907_1_404 p P)

private theorem ec48090_2907_1_415 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_97) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_97 ec48090_2907_1_16 (ec48090_2907_1_290 p P) (ec48090_2907_1_404 p P)

private theorem ec48090_2907_1_416 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 7)) ec48090_2907_1_261) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_261 Bool.false (nat_lit 7) (ec48090_2907_1_408 p P)

private theorem ec48090_2907_1_417 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 239999)) ec48090_2907_1_252) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_252 Bool.false (nat_lit 239999) (ec48090_2907_1_410 p P)

private theorem ec48090_2907_1_418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48090_2907_1_16) (Nat.mul (nat_lit 256) ec48090_2907_1_174) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_335 p P ec48090_2907_1_16 ec48090_2907_1_174 (nat_lit 256) (ec48090_2907_1_414 p P)

private theorem ec48090_2907_1_419 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_2907_1_16)) (Nat.mul (nat_lit 6) ec48090_2907_1_175) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_344 p P (nat_lit 6) (ec48090_2907_1_415 p P)

private theorem ec48090_2907_1_420 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_2907_1_16)) (Nat.mul (nat_lit 3) ec48090_2907_1_175) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_344 p P (nat_lit 3) (ec48090_2907_1_415 p P)

private theorem ec48090_2907_1_421 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_91) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_91 ec48090_2907_1_17 (ec48090_2907_1_288 p P) (ec48090_2907_1_413 p P)

private theorem ec48090_2907_1_422 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_91 (ec48090_2907_1_288 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_91 ec48090_2907_1_17 (ec48090_2907_1_288 p P) (ec48090_2907_1_413 p P)

private theorem ec48090_2907_1_423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) ec48090_2907_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_91) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_91 ec48090_2907_1_17 (ec48090_2907_1_288 p P) (ec48090_2907_1_413 p P)

private theorem ec48090_2907_1_424 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_293 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_260 ec48090_2907_1_293) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_260 ec48090_2907_1_293 Bool.false Bool.false (ec48090_2907_1_411 p P)

private theorem ec48090_2907_1_425 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_295 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_263 ec48090_2907_1_295) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_263 ec48090_2907_1_295 Bool.false Bool.false (ec48090_2907_1_416 p P)

private theorem ec48090_2907_1_426 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_234 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_258 ec48090_2907_1_234) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_258 ec48090_2907_1_234 Bool.false Bool.false (ec48090_2907_1_417 p P)

private theorem ec48090_2907_1_427 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) ec48090_2907_1_13 ec48090_2907_1_169 → @Eq Real ec48090_2907_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_2907_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_181 ec48090_2907_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_2907_1_16) ec48090_2907_1_13 ec48090_2907_1_181 ec48090_2907_1_169 (ec48090_2907_1_419 p P)

private theorem ec48090_2907_1_428 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) ec48090_2907_1_17 ec48090_2907_1_172 → @Eq Real ec48090_2907_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_2907_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_180 ec48090_2907_1_172) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_2907_1_16) ec48090_2907_1_17 ec48090_2907_1_180 ec48090_2907_1_172 (ec48090_2907_1_420 p P)

private theorem ec48090_2907_1_429 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_86 (ec48090_2907_1_285 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_86 ec48090_2907_1_13 (ec48090_2907_1_285 p P) (ec48090_2907_1_422 p P)

private theorem ec48090_2907_1_430 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_86) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_86 ec48090_2907_1_13 (ec48090_2907_1_285 p P) (ec48090_2907_1_422 p P)

private theorem ec48090_2907_1_431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) ec48090_2907_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_86) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_86 ec48090_2907_1_13 (ec48090_2907_1_285 p P) (ec48090_2907_1_422 p P)

private theorem ec48090_2907_1_432 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_83 (ec48090_2907_1_282 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_83 ec48090_2907_1_15 (ec48090_2907_1_282 p P) (ec48090_2907_1_429 p P)

private theorem ec48090_2907_1_433 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) ec48090_2907_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_83) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_83 ec48090_2907_1_15 (ec48090_2907_1_282 p P) (ec48090_2907_1_429 p P)

private theorem ec48090_2907_1_434 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_83) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_83 ec48090_2907_1_15 (ec48090_2907_1_282 p P) (ec48090_2907_1_429 p P)

private theorem ec48090_2907_1_435 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_2907_1_15)) (Nat.mul (nat_lit 3) ec48090_2907_1_162) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_343 p P (nat_lit 3) (ec48090_2907_1_434 p P)

private theorem ec48090_2907_1_436 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec48090_2907_1_15) (Nat.mul (nat_lit 1) ec48090_2907_1_163) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_335 p P ec48090_2907_1_15 ec48090_2907_1_163 (nat_lit 1) (ec48090_2907_1_433 p P)

private theorem ec48090_2907_1_437 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_2907_1_15)) (Nat.mul (nat_lit 6) ec48090_2907_1_162) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_343 p P (nat_lit 6) (ec48090_2907_1_434 p P)

private theorem ec48090_2907_1_438 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_81) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_81 ec48090_2907_1_19 (ec48090_2907_1_279 p P) (ec48090_2907_1_432 p P)

private theorem ec48090_2907_1_439 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_81 (ec48090_2907_1_279 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_81 ec48090_2907_1_19 (ec48090_2907_1_279 p P) (ec48090_2907_1_432 p P)

private theorem ec48090_2907_1_440 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) ec48090_2907_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_81) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_81 ec48090_2907_1_19 (ec48090_2907_1_279 p P) (ec48090_2907_1_432 p P)

private theorem ec48090_2907_1_441 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_13) ec48090_2907_1_166 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_42 ec48090_2907_1_13)) (Nat.add ec48090_2907_1_165 ec48090_2907_1_166) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_336 p P ec48090_2907_1_42 ec48090_2907_1_13 ec48090_2907_1_165 ec48090_2907_1_166 (ec48090_2907_1_437 p P)

private theorem ec48090_2907_1_442 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_17) ec48090_2907_1_171 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_32 ec48090_2907_1_17)) (Nat.add ec48090_2907_1_168 ec48090_2907_1_171) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_336 p P ec48090_2907_1_32 ec48090_2907_1_17 ec48090_2907_1_168 ec48090_2907_1_171 (ec48090_2907_1_435 p P)

private theorem ec48090_2907_1_443 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) ec48090_2907_1_16 ec48090_2907_1_174 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_40 ec48090_2907_1_16) (Nat.add ec48090_2907_1_167 ec48090_2907_1_174) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_341 p P ec48090_2907_1_40 ec48090_2907_1_16 ec48090_2907_1_167 ec48090_2907_1_174 (ec48090_2907_1_436 p P)

private theorem ec48090_2907_1_444 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) ec48090_2907_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_75) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_75 ec48090_2907_1_96 (ec48090_2907_1_259 p P) (ec48090_2907_1_439 p P)

private theorem ec48090_2907_1_445 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_75) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_75 ec48090_2907_1_96 (ec48090_2907_1_259 p P) (ec48090_2907_1_439 p P)

private theorem ec48090_2907_1_446 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_75 (ec48090_2907_1_259 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_75 ec48090_2907_1_96 (ec48090_2907_1_259 p P) (ec48090_2907_1_439 p P)

private theorem ec48090_2907_1_447 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_40 ec48090_2907_1_16) ec48090_2907_1_228 → @Eq Real ec48090_2907_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_40 ec48090_2907_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_158 ec48090_2907_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_340 p P ec48090_2907_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_40 ec48090_2907_1_16) ec48090_2907_1_158 ec48090_2907_1_228 (ec48090_2907_1_438 p P)

private theorem ec48090_2907_1_448 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec48090_2907_1_96)) (Nat.mul (nat_lit 594) ec48090_2907_1_156) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_339 p P ec48090_2907_1_96 ec48090_2907_1_156 (nat_lit 594) (ec48090_2907_1_445 p P)

private theorem ec48090_2907_1_449 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) ec48090_2907_1_15 ec48090_2907_1_163 → @Eq Real ec48090_2907_1_15 ec48090_2907_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_156 ec48090_2907_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P ec48090_2907_1_96 ec48090_2907_1_15 ec48090_2907_1_156 ec48090_2907_1_163 (ec48090_2907_1_445 p P)

private theorem ec48090_2907_1_450 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) ec48090_2907_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_69) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_69 ec48090_2907_1_18 (ec48090_2907_1_248 p P) (ec48090_2907_1_446 p P)

private theorem ec48090_2907_1_451 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_69 (ec48090_2907_1_248 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_69 ec48090_2907_1_18 (ec48090_2907_1_248 p P) (ec48090_2907_1_446 p P)

private theorem ec48090_2907_1_452 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_69) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_69 ec48090_2907_1_18 (ec48090_2907_1_248 p P) (ec48090_2907_1_446 p P)

private theorem ec48090_2907_1_453 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48090_2907_1_16) ec48090_2907_1_179 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec48090_2907_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48090_2907_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_159 ec48090_2907_1_179) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_333 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec48090_2907_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48090_2907_1_16) ec48090_2907_1_159 ec48090_2907_1_179 (ec48090_2907_1_448 p P)

private theorem ec48090_2907_1_454 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) ec48090_2907_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_52) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_52 ec48090_2907_1_12 (ec48090_2907_1_240 p P) (ec48090_2907_1_451 p P)

private theorem ec48090_2907_1_455 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_52 (ec48090_2907_1_240 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_52 ec48090_2907_1_12 (ec48090_2907_1_240 p P) (ec48090_2907_1_451 p P)

private theorem ec48090_2907_1_456 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_52) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_52 ec48090_2907_1_12 (ec48090_2907_1_240 p P) (ec48090_2907_1_451 p P)

private theorem ec48090_2907_1_457 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_95 p) (ec48090_2907_1_152 P)) (Nat.add ec48090_2907_1_203 ec48090_2907_1_187) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_366 p P (ec48090_2907_1_393 p P)

private theorem ec48090_2907_1_458 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_22 (ec48090_2907_1_132 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_22 (ec48090_2907_1_216 p P) (ec48090_2907_1_132 p) (ec48090_2907_1_455 p P)

private theorem ec48090_2907_1_459 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_216 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_22) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_22 (ec48090_2907_1_216 p P) (ec48090_2907_1_132 p) (ec48090_2907_1_455 p P)

private theorem ec48090_2907_1_460 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_216 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_22) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_22 (ec48090_2907_1_216 p P) (ec48090_2907_1_132 p) (ec48090_2907_1_455 p P)

private theorem ec48090_2907_1_461 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) ec48090_2907_1_71 ec48090_2907_1_209 → @Eq Real ec48090_2907_1_71 ec48090_2907_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_150 ec48090_2907_1_209) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P ec48090_2907_1_12 ec48090_2907_1_71 ec48090_2907_1_150 ec48090_2907_1_209 (ec48090_2907_1_456 p P)

private theorem ec48090_2907_1_462 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) ec48090_2907_1_0 (ec48090_2907_1_123 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_329 p P ec48090_2907_1_0 ec48090_2907_1_39 (ec48090_2907_1_123 p) (ec48090_2907_1_458 p P)

private theorem ec48090_2907_1_463 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) ec48090_2907_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 ec48090_2907_1_0) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P ec48090_2907_1_0 ec48090_2907_1_39 (ec48090_2907_1_123 p) (ec48090_2907_1_458 p P)

private theorem ec48090_2907_1_464 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_2907_1_39) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 ec48090_2907_1_0) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P ec48090_2907_1_0 ec48090_2907_1_39 (ec48090_2907_1_123 p) (ec48090_2907_1_458 p P)

private theorem ec48090_2907_1_465 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_173 p P) ec48090_2907_1_19) ec48090_2907_1_236 → @Eq Real (ec48090_2907_1_216 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_173 p P) ec48090_2907_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_146 ec48090_2907_1_236) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_340 p P (ec48090_2907_1_216 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_173 p P) ec48090_2907_1_19) ec48090_2907_1_146 ec48090_2907_1_236 (ec48090_2907_1_459 p P)

private theorem ec48090_2907_1_466 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_2907_1_119 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_131 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_330 p P (nat_lit 1) (ec48090_2907_1_119 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 54734224)) (ec48090_2907_1_462 p P)

private theorem ec48090_2907_1_467 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P)) (ec48090_2907_1_119 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_131 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_328 p P (nat_lit 1) (ec48090_2907_1_119 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 54734224)) (ec48090_2907_1_462 p P)

private theorem ec48090_2907_1_468 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) ec48090_2907_1_96 ec48090_2907_1_157 → @Eq Real ec48090_2907_1_96 ec48090_2907_1_39 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_143 ec48090_2907_1_157) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P ec48090_2907_1_39 ec48090_2907_1_96 ec48090_2907_1_143 ec48090_2907_1_157 (ec48090_2907_1_464 p P)

private theorem ec48090_2907_1_469 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_2907_1_39 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add (nat_lit 0) ec48090_2907_1_140) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_334 p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_2907_1_39 (nat_lit 0) ec48090_2907_1_140 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48090_2907_1_331 p P)) (ec48090_2907_1_463 p P)

private theorem ec48090_2907_1_470 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add (nat_lit 0) ec48090_2907_1_140) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_469 p P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec48090_2907_1_471 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_2907_1_85 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_47 p) (ec48090_2907_1_14 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_262 ec48090_2907_1_196) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_397 p P (ec48090_2907_1_377 p P)

private theorem ec48090_2907_1_472 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (ec48090_2907_1_14 p) ec48090_2907_1_207 → @LE.le Real Real.instLE (ec48090_2907_1_119 p) (ec48090_2907_1_14 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_137 ec48090_2907_1_207) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_333 p P (ec48090_2907_1_119 p) (ec48090_2907_1_14 p) ec48090_2907_1_137 ec48090_2907_1_207 (ec48090_2907_1_466 p P)

private theorem ec48090_2907_1_473 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_51 p) ec48090_2907_1_18)) (Nat.add ec48090_2907_1_213 ec48090_2907_1_154) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_336 p P (ec48090_2907_1_51 p) ec48090_2907_1_18 ec48090_2907_1_213 ec48090_2907_1_154 (ec48090_2907_1_351 p P) (ec48090_2907_1_452 p P)

private theorem ec48090_2907_1_474 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_2907_1_101 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec48090_2907_1_49 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_195 ec48090_2907_1_188) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_391 p P (ec48090_2907_1_389 p P)

private theorem ec48090_2907_1_475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 4794849)) ec48090_2907_1_149) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_149 Bool.true (nat_lit 4794849) (ec48090_2907_1_470 p P)

private theorem ec48090_2907_1_476 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_195 ec48090_2907_1_188) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_474 p P (ec48090_2907_1_84 p).2.1

private theorem ec48090_2907_1_477 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (ec48090_2907_1_119 p) ec48090_2907_1_136 → @Eq Real (ec48090_2907_1_119 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_51 p) ec48090_2907_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_243 ec48090_2907_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_51 p) ec48090_2907_1_18) (ec48090_2907_1_119 p) ec48090_2907_1_243 ec48090_2907_1_136 (ec48090_2907_1_473 p P)

private theorem ec48090_2907_1_478 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 479)) ec48090_2907_1_245) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_245 Bool.false (nat_lit 479) (ec48090_2907_1_476 p P)

private theorem ec48090_2907_1_479 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_220 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_153 ec48090_2907_1_220) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_153 ec48090_2907_1_220 Bool.true Bool.false (ec48090_2907_1_475 p P)

private theorem ec48090_2907_1_480 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_2907_1_118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec48090_2907_1_85 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_198 ec48090_2907_1_184) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_385 p P (ec48090_2907_1_399 p P)

private theorem ec48090_2907_1_481 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_198 ec48090_2907_1_184) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_480 p P (ec48090_2907_1_104 p).2.1

private theorem ec48090_2907_1_482 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_262 ec48090_2907_1_196) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_471 p P ((ec48090_2907_1_65 p).2.2.2.2.2.2.2.2.2.2.1 (ec48090_2907_1_348 p))

private theorem ec48090_2907_1_483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_246 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_249 ec48090_2907_1_246) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_249 ec48090_2907_1_246 Bool.false Bool.false (ec48090_2907_1_478 p P)

private theorem ec48090_2907_1_484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 7)) ec48090_2907_1_244) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_244 Bool.false (nat_lit 7) (ec48090_2907_1_481 p P)

private theorem ec48090_2907_1_485 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_2907_1_71 ec48090_2907_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_150 ec48090_2907_1_209) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_461 p P (ec48090_2907_1_328 p P ec48090_2907_1_127 ec48090_2907_1_71 (ec48090_2907_1_321 p P) (ec48090_2907_1_350 p P))

private theorem ec48090_2907_1_486 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_150 ec48090_2907_1_209) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_485 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec48090_2907_1_56 Bool.false (nat_lit 1000000) (nat_lit 1) ec48090_2907_1_33)

private theorem ec48090_2907_1_487 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 479)) ec48090_2907_1_286) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_286 Bool.false (nat_lit 479) (ec48090_2907_1_482 p P)

private theorem ec48090_2907_1_488 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 240455)) ec48090_2907_1_239) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_239 Bool.false (nat_lit 240455) (ec48090_2907_1_486 p P)

private theorem ec48090_2907_1_489 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_224 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_287 ec48090_2907_1_224) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_287 ec48090_2907_1_224 Bool.false Bool.true (ec48090_2907_1_487 p P)

private theorem ec48090_2907_1_490 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_118 p) (ec48090_2907_1_152 P))) (Nat.add ec48090_2907_1_182 ec48090_2907_1_186) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_401 p P (ec48090_2907_1_395 p P)

private theorem ec48090_2907_1_491 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_269 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_242 ec48090_2907_1_269) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_242 ec48090_2907_1_269 Bool.false Bool.false (ec48090_2907_1_488 p P)

private theorem ec48090_2907_1_492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (ec48090_2907_1_193 p P) ec48090_2907_1_176 → @Eq Real (ec48090_2907_1_193 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_118 p) (ec48090_2907_1_152 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_241 ec48090_2907_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_118 p) (ec48090_2907_1_152 P)) (ec48090_2907_1_193 p P) ec48090_2907_1_241 ec48090_2907_1_176 (ec48090_2907_1_490 p P)

private theorem ec48090_2907_1_493 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_173 p P) ec48090_2907_1_19) (Nat.add ec48090_2907_1_200 ec48090_2907_1_160) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_373 p P (ec48090_2907_1_440 p P)

private theorem ec48090_2907_1_494 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec48090_2907_1_119 p) (ec48090_2907_1_14 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_137 ec48090_2907_1_207) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_472 p P (ec48090_2907_1_355 p P)

private theorem ec48090_2907_1_495 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_137 ec48090_2907_1_207) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_494 p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec48090_2907_1_110 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec48090_2907_1_11 p) (ec48090_2907_1_347 p))

private theorem ec48090_2907_1_496 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_2907_1_173 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_95 p) (ec48090_2907_1_152 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_201 ec48090_2907_1_247) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_374 p P (ec48090_2907_1_457 p P)

private theorem ec48090_2907_1_497 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 455)) ec48090_2907_1_232) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_232 Bool.false (nat_lit 455) (ec48090_2907_1_495 p P)

private theorem ec48090_2907_1_498 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_2907_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_2907_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_180 ec48090_2907_1_172) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_428 p P (ec48090_2907_1_423 p P)

private theorem ec48090_2907_1_499 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_180 ec48090_2907_1_172) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_498 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 125) (nat_lit 3) (nat_lit 5) ((by decide +kernel)))

private theorem ec48090_2907_1_500 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 455)) ec48090_2907_1_231) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_231 Bool.false (nat_lit 455) (ec48090_2907_1_499 p P)

private theorem ec48090_2907_1_501 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_2907_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_2907_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_181 ec48090_2907_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_427 p P (ec48090_2907_1_431 p P)

private theorem ec48090_2907_1_502 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_181 ec48090_2907_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_501 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))

private theorem ec48090_2907_1_503 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 240455)) ec48090_2907_1_230) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_230 Bool.false (nat_lit 240455) (ec48090_2907_1_502 p P)

private theorem ec48090_2907_1_504 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_229 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_235 ec48090_2907_1_229) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_235 ec48090_2907_1_229 Bool.false Bool.false (ec48090_2907_1_500 p P)

private theorem ec48090_2907_1_505 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_40 ec48090_2907_1_16) (Nat.add ec48090_2907_1_167 ec48090_2907_1_174) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_443 p P (ec48090_2907_1_414 p P)

private theorem ec48090_2907_1_506 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_32 ec48090_2907_1_17)) (Nat.add ec48090_2907_1_168 ec48090_2907_1_171) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_442 p P (ec48090_2907_1_421 p P)

private theorem ec48090_2907_1_507 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_289 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_233 ec48090_2907_1_289) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_233 ec48090_2907_1_289 Bool.false Bool.false (ec48090_2907_1_503 p P)

private theorem ec48090_2907_1_508 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) ec48090_2907_1_18 ec48090_2907_1_155 → @Eq Real ec48090_2907_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_32 ec48090_2907_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_227 ec48090_2907_1_155) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_32 ec48090_2907_1_17) ec48090_2907_1_18 ec48090_2907_1_227 ec48090_2907_1_155 (ec48090_2907_1_506 p P)

private theorem ec48090_2907_1_509 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_42 ec48090_2907_1_13)) (Nat.add ec48090_2907_1_165 ec48090_2907_1_166) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_441 p P (ec48090_2907_1_430 p P)

private theorem ec48090_2907_1_510 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec48090_2907_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48090_2907_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_159 ec48090_2907_1_179) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_453 p P (ec48090_2907_1_418 p P)

private theorem ec48090_2907_1_511 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_159 ec48090_2907_1_179) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_510 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec48090_2907_1_512 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec48090_2907_1_193 p P) (ec48090_2907_1_216 p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_178 ec48090_2907_1_147) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_412 p P (ec48090_2907_1_460 p P)

private theorem ec48090_2907_1_513 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_2907_1_331 p P) ec48090_2907_1_12 ec48090_2907_1_151 → @Eq Real ec48090_2907_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_42 ec48090_2907_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_225 ec48090_2907_1_151) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_332 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_42 ec48090_2907_1_13) ec48090_2907_1_12 ec48090_2907_1_225 ec48090_2907_1_151 (ec48090_2907_1_509 p P)

private theorem ec48090_2907_1_514 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 5640)) ec48090_2907_1_226) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_226 Bool.false (nat_lit 5640) (ec48090_2907_1_511 p P)

private theorem ec48090_2907_1_515 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_2907_1_15 ec48090_2907_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_156 ec48090_2907_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_449 p P (ec48090_2907_1_433 p P)

private theorem ec48090_2907_1_516 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_156 ec48090_2907_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_515 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec48090_2907_1_517 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 1444095)) ec48090_2907_1_221) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_221 Bool.false (nat_lit 1444095) (ec48090_2907_1_516 p P)

private theorem ec48090_2907_1_518 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_2907_1_96 ec48090_2907_1_39 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_143 ec48090_2907_1_157) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_468 p P (ec48090_2907_1_444 p P)

private theorem ec48090_2907_1_519 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_143 ec48090_2907_1_157) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_518 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec48090_2907_1_96 ec48090_2907_1_39 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec48090_2907_1_520 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_2907_1_193 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_118 p) (ec48090_2907_1_152 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_241 ec48090_2907_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_492 p P (ec48090_2907_1_405 p P)

private theorem ec48090_2907_1_521 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 4794849)) ec48090_2907_1_219) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_219 Bool.false (nat_lit 4794849) (ec48090_2907_1_519 p P)

private theorem ec48090_2907_1_522 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_2907_1_119 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_51 p) ec48090_2907_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_243 ec48090_2907_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_477 p P (ec48090_2907_1_467 p P)

private theorem ec48090_2907_1_523 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_258 ec48090_2907_1_234) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_426 p P (ec48090_2907_1_497 p P)

private theorem ec48090_2907_1_524 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_243 ec48090_2907_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_522 p P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec48090_2907_1_110 p) (ec48090_2907_1_25 p) Bool.false (nat_lit 1000) (nat_lit 1) (ec48090_2907_1_109 p) ((by decide +kernel))).1 (ec48090_2907_1_316 p))

private theorem ec48090_2907_1_525 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 455)) ec48090_2907_1_275) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_275 Bool.false (nat_lit 455) (ec48090_2907_1_524 p P)

private theorem ec48090_2907_1_526 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_300 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_277 ec48090_2907_1_300) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_277 ec48090_2907_1_300 Bool.false Bool.false (ec48090_2907_1_525 p P)

private theorem ec48090_2907_1_527 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_2907_1_216 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_2907_1_173 p P) ec48090_2907_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_146 ec48090_2907_1_236) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_465 p P (ec48090_2907_1_493 p P)

private theorem ec48090_2907_1_528 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_249 ec48090_2907_1_246) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_483 p P (ec48090_2907_1_484 p P)

private theorem ec48090_2907_1_529 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_2907_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_40 ec48090_2907_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_158 ec48090_2907_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_447 p P (ec48090_2907_1_505 p P)

private theorem ec48090_2907_1_530 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_158 ec48090_2907_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_529 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec48090_2907_1_531 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 7)) ec48090_2907_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_272 Bool.false (nat_lit 7) (ec48090_2907_1_530 p P)

private theorem ec48090_2907_1_532 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_223 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_274 ec48090_2907_1_223) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_274 ec48090_2907_1_223 Bool.false Bool.false (ec48090_2907_1_531 p P)

private theorem ec48090_2907_1_533 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_2907_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_32 ec48090_2907_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_227 ec48090_2907_1_155) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_508 p P (ec48090_2907_1_450 p P)

private theorem ec48090_2907_1_534 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_227 ec48090_2907_1_155) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_533 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec48090_2907_1_535 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 455)) ec48090_2907_1_270) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_270 Bool.false (nat_lit 455) (ec48090_2907_1_534 p P)

private theorem ec48090_2907_1_536 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_2907_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_2907_1_42 ec48090_2907_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_225 ec48090_2907_1_151) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_513 p P (ec48090_2907_1_454 p P)

private theorem ec48090_2907_1_537 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_225 ec48090_2907_1_151) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_536 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec48090_2907_1_538 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_294 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_271 ec48090_2907_1_294) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_271 ec48090_2907_1_294 Bool.false Bool.false (ec48090_2907_1_535 p P)

private theorem ec48090_2907_1_539 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_267 ec48090_2907_1_291) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_379 p P (ec48090_2907_1_523 p P)

private theorem ec48090_2907_1_540 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ (nat_lit 240455)) ec48090_2907_1_268) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P ec48090_2907_1_268 Bool.false (nat_lit 240455) (ec48090_2907_1_537 p P)

private theorem ec48090_2907_1_541 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_260 ec48090_2907_1_293) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_424 p P (ec48090_2907_1_528 p P)

private theorem ec48090_2907_1_542 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_153 ec48090_2907_1_220) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_479 p P (ec48090_2907_1_521 p P)

private theorem ec48090_2907_1_543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_235 ec48090_2907_1_229) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_504 p P (ec48090_2907_1_514 p P)

private theorem ec48090_2907_1_544 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_242 ec48090_2907_1_269) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_491 p P (ec48090_2907_1_540 p P)

private theorem ec48090_2907_1_545 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_274 ec48090_2907_1_223) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_532 p P (ec48090_2907_1_517 p P)

private theorem ec48090_2907_1_546 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_263 ec48090_2907_1_295) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_425 p P (ec48090_2907_1_544 p P)

private theorem ec48090_2907_1_547 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_306 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_305 ec48090_2907_1_306) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_305 ec48090_2907_1_306 Bool.false Bool.false (ec48090_2907_1_546 p P)

private theorem ec48090_2907_1_548 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_233 ec48090_2907_1_289) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_507 p P (ec48090_2907_1_543 p P)

private theorem ec48090_2907_1_549 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_303 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_298 ec48090_2907_1_303) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_298 ec48090_2907_1_303 Bool.false Bool.false (ec48090_2907_1_548 p P)

private theorem ec48090_2907_1_550 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_271 ec48090_2907_1_294) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_538 p P (ec48090_2907_1_545 p P)

private theorem ec48090_2907_1_551 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_298 ec48090_2907_1_303) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_549 p P (ec48090_2907_1_539 p P)

private theorem ec48090_2907_1_552 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) ec48090_2907_1_342 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_320 ec48090_2907_1_342) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P ec48090_2907_1_320 ec48090_2907_1_342 Bool.false Bool.true (ec48090_2907_1_551 p P)

private theorem ec48090_2907_1_553 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add ec48090_2907_1_305 ec48090_2907_1_306) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_547 p P (ec48090_2907_1_550 p P)

private theorem ec48090_2907_1_554 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec48090_2907_1_88 (ec48090_2907_1_170 p P)) (ec48090_2907_1_170 p P) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_211 p P

private theorem ec48090_2907_1_555 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_2907_1_23 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_256 p P

private theorem ec48090_2907_1_556 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_112 p) → @LE.le Real Real.instLE (ec48090_2907_1_112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_126 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_126 P)))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_185 p P

private theorem ec48090_2907_1_557 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_92 p) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_92 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_2907_1_92 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_92 p) → @LE.le Real Real.instLE (ec48090_2907_1_92 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_2907_1_126 P) → @LE.le Real Real.instLE (ec48090_2907_1_126 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_126 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_92 p) (ec48090_2907_1_126 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_2907_1_126 P))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_164 p P

private theorem ec48090_2907_1_559 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_338 p P

private theorem ec48090_2907_1_561 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P) ec48090_2907_1_7 (ec48090_2907_1_177 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_304 p P

private theorem ec48090_2907_1_562 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P) ec48090_2907_1_23 (ec48090_2907_1_250 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_254 p P

private theorem ec48090_2907_1_565 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_2907_1_331 p P) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_337 p P

private theorem ec48090_2907_1_566 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_2907_1_23 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_2907_1_257 p P

private theorem ec48090_2907_1_568 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec48090_2907_1_212 p P) (ec48090_2907_1_190 p P)) → @LT.lt Real Real.instLT (ec48090_2907_1_563 p P) (ec48090_2907_1_567 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec48090_2907_1_212 p P) (ec48090_2907_1_190 p P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec48090_2907_1_567 p P) (ec48090_2907_1_563 p P) h

private theorem ec48090_2907_1_569 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec48090_2907_1_212 p P) (ec48090_2907_1_190 p P)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_558 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec48090_2907_1_212 p P) (ec48090_2907_1_190 p P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec48090_2907_1_23 (ec48090_2907_1_250 p P) (Nat.add ec48090_2907_1_74 ec48090_2907_1_90) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_558 p P) (nat_lit 0) (ec48090_2907_1_41 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48090_2907_1_564 p P)) (ec48090_2907_1_566 p P (nat_lit 1) (ec48090_2907_1_558 p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec48090_2907_1_561 p P)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48090_2907_1_564 p P) ec48090_2907_1_74 ec48090_2907_1_90 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48090_2907_1_564 p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_567 p P) (nat_lit 0) ec48090_2907_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48090_2907_1_564 p P)) (ec48090_2907_1_555 p P ec48090_2907_1_7 (ec48090_2907_1_567 p P) (ec48090_2907_1_560 p P) (ec48090_2907_1_562 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_563 p P) (ec48090_2907_1_567 p P) ((ec48090_2907_1_556 p P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec48090_2907_1_82 p) ec48090_2907_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 30))).1 (@norm_nonneg OAI.NumberTheory.Transcendence.Tensor.Plane ec48090_2907_1_134 P)) (ec48090_2907_1_568 p P h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48090_2907_1_564 p P) (ec48090_2907_1_567 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec48090_2907_1_558 p P)) ec48090_2907_1_66 ec48090_2907_1_61 (ec48090_2907_1_566 p P ec48090_2907_1_7 (ec48090_2907_1_567 p P) (ec48090_2907_1_560 p P) (ec48090_2907_1_562 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48090_2907_1_564 p P) (ec48090_2907_1_558 p P) ec48090_2907_1_50 (nat_lit 10) (ec48090_2907_1_555 p P (nat_lit 1) (ec48090_2907_1_558 p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec48090_2907_1_561 p P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec48090_2907_1_567 p P) (ec48090_2907_1_558 p P) Bool.false (nat_lit 10) (nat_lit 0) (ec48090_2907_1_554 p P))))

private theorem ec48090_2907_1_570 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec48090_2907_1_212 p P) (ec48090_2907_1_190 p P)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_2907_1_112 p) (ec48090_2907_1_126 P)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec48090_2907_1_212 p P) (ec48090_2907_1_190 p P))) ↦ (ec48090_2907_1_183 p P).1 ((ec48090_2907_1_104 p).1 (ec48090_2907_1_348 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48090_2907_1_148 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48090_2907_1_148 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec48090_2907_1_558 p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec48090_2907_1_557 p P).1 ((ec48090_2907_1_78 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_110 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4004) ec48090_2907_1_27 (ec48090_2907_1_129 p) ec48090_2907_1_117 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_110 p) (nat_lit 0) ec48090_2907_1_67 (ec48090_2907_1_144 p) (ec48090_2907_1_237 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec48090_2907_1_199 p Bool.false Bool.false (ec48090_2907_1_161 p Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48090_2907_1_141 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_2907_1_25 p) (nat_lit 0) ec48090_2907_1_45 (ec48090_2907_1_145 p) (ec48090_2907_1_278 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)).1)) (ec48090_2907_1_308 p))) (ec48090_2907_1_11 p)))) (ec48090_2907_1_569 p P h)))

private theorem ec48090_2907_1_571 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec48090_2907_1_212 p P) (ec48090_2907_1_190 p P)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec48090_2907_1_212 p P) (ec48090_2907_1_190 p P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 54734224) ec48090_2907_1_131 (ec48090_2907_1_326 p P) (Nat.add ec48090_2907_1_345 ec48090_2907_1_346) (ec48090_2907_1_565 p P ec48090_2907_1_345 ec48090_2907_1_346 Bool.true Bool.true (ec48090_2907_1_565 p P ec48090_2907_1_318 ec48090_2907_1_324 Bool.true Bool.false (ec48090_2907_1_565 p P ec48090_2907_1_297 ec48090_2907_1_302 Bool.true Bool.false (ec48090_2907_1_565 p P ec48090_2907_1_281 ec48090_2907_1_253 Bool.false Bool.true (ec48090_2907_1_559 p P ec48090_2907_1_280 Bool.false (nat_lit 7) (ec48090_2907_1_520 p P ((ec48090_2907_1_556 p P).2.2.2.2.2.2.1 (ec48090_2907_1_570 p P h)))) (ec48090_2907_1_542 p P)) (ec48090_2907_1_541 p P)) (ec48090_2907_1_553 p P)) (ec48090_2907_1_552 p P (ec48090_2907_1_565 p P ec48090_2907_1_311 ec48090_2907_1_309 Bool.false Bool.true (ec48090_2907_1_526 p P (ec48090_2907_1_386 p P (ec48090_2907_1_559 p P ec48090_2907_1_283 Bool.false (nat_lit 7) (ec48090_2907_1_496 p P ((ec48090_2907_1_557 p P).2.2.2.2.2.1 (ec48090_2907_1_569 p P h)))))) (ec48090_2907_1_565 p P ec48090_2907_1_276 ec48090_2907_1_296 Bool.false Bool.true (ec48090_2907_1_559 p P ec48090_2907_1_273 Bool.false (nat_lit 7) (ec48090_2907_1_527 p P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec48090_2907_1_567 p P) (ec48090_2907_1_558 p P) Bool.false (nat_lit 10) (nat_lit 1) (ec48090_2907_1_554 p P) ((by decide +kernel))).1 (ec48090_2907_1_569 p P h)))) (ec48090_2907_1_489 p P (ec48090_2907_1_559 p P ec48090_2907_1_222 Bool.true (nat_lit 7) (ec48090_2907_1_512 p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec48090_2907_1_563 p P) (ec48090_2907_1_567 p P) (ec48090_2907_1_568 p P h) (ec48090_2907_1_570 p P h))))))))) ((by decide +kernel))

private theorem ec48090_3697_1_17 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2

private theorem ec48090_3697_1_19 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec48090_3697_1_17 p).2

private theorem ec48090_3697_1_57 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec48090_3697_1_35) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec48090_3697_1_35 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec48090_3697_1_35

private theorem ec48090_3697_1_62 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3697_1_43 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_43 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec48090_3697_1_43 p)

private theorem ec48090_3697_1_92 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec48090_3697_1_102 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec48090_3697_1_38)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ec48090_3697_1_38) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec48090_3697_1_38

private theorem ec48090_3697_1_117 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec48090_3697_1_51 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_51 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec48090_3697_1_51 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

private theorem ec48090_3697_1_122 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_41 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_41 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_41 p) → @LT.lt Real Real.instLT (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_41 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48090_3697_1_41 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_41 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48090_3697_1_41 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_41 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_41 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_41 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_41 p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_41 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_3697_1_41 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_41 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_3697_1_41 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_41 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_41 p) → @LE.le Real Real.instLE (ec48090_3697_1_41 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_41 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_41 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_41 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_41 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_41 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_41 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_41 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_41 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec48090_3697_1_41 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

private theorem ec48090_3697_1_133 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec48090_3697_1_35) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec48090_3697_1_35 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec48090_3697_1_167 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_43 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_3697_1_43 p) ec48090_3697_1_38)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_3697_1_43 p) ec48090_3697_1_38)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48090_3697_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_43 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_43 p) → @LE.le Real Real.instLE (ec48090_3697_1_43 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_3697_1_43 p) ec48090_3697_1_38) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec48090_3697_1_43 p) ec48090_3697_1_38 ((by decide +kernel))).2

private theorem ec48090_3697_1_174 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec48090_3697_1_171 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_171 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec48090_3697_1_171 p)

private theorem ec48090_3697_1_203 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec48090_3697_1_89 (ec48090_3697_1_41 p)) (ec48090_3697_1_41 p) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48090_3697_1_89 (ec48090_3697_1_41 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec48090_3697_1_44)

private theorem ec48090_3697_1_206 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec48090_3697_1_101) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1000000) ec48090_3697_1_51)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec48090_3697_1_101 ec48090_3697_1_51 Bool.false (nat_lit 1000000) (nat_lit 0) ec48090_3697_1_57

private theorem ec48090_3697_1_209 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_162 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_3697_1_162 p) ec48090_3697_1_39)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_3697_1_162 p) ec48090_3697_1_39)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48090_3697_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_162 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_162 p) → @LE.le Real Real.instLE (ec48090_3697_1_162 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48090_3697_1_162 p) ec48090_3697_1_39) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec48090_3697_1_162 p) ec48090_3697_1_39 ((by decide +kernel))).2

private theorem ec48090_3697_1_210 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000000004) ec48090_3697_1_33 (ec48090_3697_1_175 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000000004) ec48090_3697_1_33 (ec48090_3697_1_175 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_33 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000000004) ec48090_3697_1_33 (ec48090_3697_1_175 p)

private theorem ec48090_3697_1_213 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000000004) ec48090_3697_1_33 (ec48090_3697_1_175 p) ec48090_3697_1_33 (ec48090_3697_1_175 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000000004) ec48090_3697_1_33 (ec48090_3697_1_175 p)

private theorem ec48090_3697_1_214 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000000004) ec48090_3697_1_33 (ec48090_3697_1_175 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000000004) ec48090_3697_1_33 (ec48090_3697_1_175 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_33 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000000004) ec48090_3697_1_33 (ec48090_3697_1_175 p)

private theorem ec48090_3697_1_218 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec48090_3697_1_177 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec48090_3697_1_177 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec48090_3697_1_17 p).1

private theorem ec48090_3697_1_222 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_43 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_190 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_43 p) (ec48090_3697_1_190 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_43 p) → @LT.lt Real Real.instLT (ec48090_3697_1_190 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_43 p) (ec48090_3697_1_190 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48090_3697_1_43 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_190 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_43 p) (ec48090_3697_1_190 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48090_3697_1_43 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec48090_3697_1_190 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_43 p) (ec48090_3697_1_190 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_43 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_190 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_43 p) (ec48090_3697_1_190 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_43 p) → @LE.le Real Real.instLE (ec48090_3697_1_190 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_43 p) (ec48090_3697_1_190 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_3697_1_43 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_190 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_43 p) (ec48090_3697_1_190 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_3697_1_43 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48090_3697_1_190 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_43 p) (ec48090_3697_1_190 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_43 p) → @LE.le Real Real.instLE (ec48090_3697_1_43 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_43 p) (ec48090_3697_1_190 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_190 p) → @LE.le Real Real.instLE (ec48090_3697_1_190 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_43 p) (ec48090_3697_1_190 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_43 p) (ec48090_3697_1_190 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_43 p) (ec48090_3697_1_190 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_43 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_190 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_43 p) (ec48090_3697_1_190 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_43 p) (ec48090_3697_1_190 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_43 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_190 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec48090_3697_1_43 p) (ec48090_3697_1_190 p)

private theorem ec48090_3697_1_229 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec48090_3697_1_181 (ec48090_3697_1_47 p)) (ec48090_3697_1_47 p) Bool.false (nat_lit 1000) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48090_3697_1_181 (ec48090_3697_1_47 p) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

private theorem ec48090_3697_1_230 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205 ec48090_3697_1_34 ec48090_3697_1_205 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205

private theorem ec48090_3697_1_237 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205

private theorem ec48090_3697_1_238 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205

private theorem ec48090_3697_1_260 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec48090_3697_1_45 (ec48090_3697_1_249 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec48090_3697_1_45 (ec48090_3697_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_45 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec48090_3697_1_45 (ec48090_3697_1_249 p)

private theorem ec48090_3697_1_262 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec48090_3697_1_45 (ec48090_3697_1_249 p) ec48090_3697_1_45 (ec48090_3697_1_249 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec48090_3697_1_45 (ec48090_3697_1_249 p)

private theorem ec48090_3697_1_263 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec48090_3697_1_45 (ec48090_3697_1_249 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec48090_3697_1_45 (ec48090_3697_1_249 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_45 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec48090_3697_1_45 (ec48090_3697_1_249 p)

private theorem ec48090_3697_1_269 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48090_3697_1_85 (ec48090_3697_1_255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48090_3697_1_85 (ec48090_3697_1_255 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_85 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec48090_3697_1_85 (ec48090_3697_1_255 p)

private theorem ec48090_3697_1_270 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48090_3697_1_82 (ec48090_3697_1_256 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec48090_3697_1_82 (ec48090_3697_1_256 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_82 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec48090_3697_1_82 (ec48090_3697_1_256 p)

private theorem ec48090_3697_1_274 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48090_3697_1_82 (ec48090_3697_1_256 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48090_3697_1_82 (ec48090_3697_1_256 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec48090_3697_1_82 (ec48090_3697_1_256 p)

private theorem ec48090_3697_1_275 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48090_3697_1_85 (ec48090_3697_1_255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48090_3697_1_85 (ec48090_3697_1_255 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec48090_3697_1_85 (ec48090_3697_1_255 p)

private theorem ec48090_3697_1_276 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48090_3697_1_85 (ec48090_3697_1_255 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48090_3697_1_85 (ec48090_3697_1_255 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_85 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec48090_3697_1_85 (ec48090_3697_1_255 p)

private theorem ec48090_3697_1_277 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48090_3697_1_82 (ec48090_3697_1_256 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec48090_3697_1_82 (ec48090_3697_1_256 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_82 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec48090_3697_1_82 (ec48090_3697_1_256 p)

private theorem ec48090_3697_1_278 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48090_3697_1_82 (ec48090_3697_1_256 p) ec48090_3697_1_82 (ec48090_3697_1_256 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec48090_3697_1_82 (ec48090_3697_1_256 p)

private theorem ec48090_3697_1_279 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48090_3697_1_85 (ec48090_3697_1_255 p) ec48090_3697_1_85 (ec48090_3697_1_255 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec48090_3697_1_85 (ec48090_3697_1_255 p)

private theorem ec48090_3697_1_280 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_271 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_271 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_271 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48090_3697_1_271 p)

private theorem ec48090_3697_1_281 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_271 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48090_3697_1_271 p)

private theorem ec48090_3697_1_285 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec48090_3697_1_37 (ec48090_3697_1_267 p) ec48090_3697_1_37 (ec48090_3697_1_267 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4004) ec48090_3697_1_37 (ec48090_3697_1_267 p)

private theorem ec48090_3697_1_287 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec48090_3697_1_37 (ec48090_3697_1_267 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec48090_3697_1_37 (ec48090_3697_1_267 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_37 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4004) ec48090_3697_1_37 (ec48090_3697_1_267 p)

private theorem ec48090_3697_1_288 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec48090_3697_1_37 (ec48090_3697_1_267 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec48090_3697_1_37 (ec48090_3697_1_267 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_37 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4004) ec48090_3697_1_37 (ec48090_3697_1_267 p)

private theorem ec48090_3697_1_290 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_284 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48090_3697_1_284 p)

private theorem ec48090_3697_1_291 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_284 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48090_3697_1_284 p)

private theorem ec48090_3697_1_293 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec48090_3697_1_289 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_289 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_289 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec48090_3697_1_289 p))) (And (@LT.lt Real Real.instLT (ec48090_3697_1_289 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec48090_3697_1_289 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_289 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec48090_3697_1_289 p))) (@LE.le Real Real.instLE (ec48090_3697_1_289 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec48090_3697_1_289 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec48090_3697_1_289 p)

private theorem ec48090_3697_1_299 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_164 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_258 Q) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_164 p) (ec48090_3697_1_258 Q))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_164 p) → @LT.lt Real Real.instLT (ec48090_3697_1_258 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_164 p) (ec48090_3697_1_258 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48090_3697_1_164 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_258 Q) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_164 p) (ec48090_3697_1_258 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48090_3697_1_164 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec48090_3697_1_258 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_164 p) (ec48090_3697_1_258 Q))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_164 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_258 Q) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_164 p) (ec48090_3697_1_258 Q))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_164 p) → @LE.le Real Real.instLE (ec48090_3697_1_258 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_164 p) (ec48090_3697_1_258 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_3697_1_164 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_258 Q) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_164 p) (ec48090_3697_1_258 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_3697_1_164 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48090_3697_1_258 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_164 p) (ec48090_3697_1_258 Q))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_164 p) → @LE.le Real Real.instLE (ec48090_3697_1_164 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_164 p) (ec48090_3697_1_258 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_258 Q) → @LE.le Real Real.instLE (ec48090_3697_1_258 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_164 p) (ec48090_3697_1_258 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_164 p) (ec48090_3697_1_258 Q)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_164 p) (ec48090_3697_1_258 Q))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_164 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_258 Q)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_164 p) (ec48090_3697_1_258 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_164 p) (ec48090_3697_1_258 Q))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_164 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_258 Q)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec48090_3697_1_164 p) (ec48090_3697_1_258 Q)

private theorem ec48090_3697_1_302 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_284 p) ec48090_3697_1_105 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_284 p) (Nat.mul (Nat.succ n) ec48090_3697_1_105) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48090_3697_1_284 p) ec48090_3697_1_105

private theorem ec48090_3697_1_307 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000000004) ec48090_3697_1_33 (ec48090_3697_1_175 p) ec48090_3697_1_10 ec48090_3697_1_143 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000000004) ec48090_3697_1_33 (ec48090_3697_1_175 p) ec48090_3697_1_10 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_3697_1_143 (ec48090_3697_1_213 p)

private theorem ec48090_3697_1_309 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004004) ec48090_3697_1_76 (ec48090_3697_1_298 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004004) ec48090_3697_1_76 (ec48090_3697_1_298 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004004) ec48090_3697_1_76 (ec48090_3697_1_298 p)

private theorem ec48090_3697_1_310 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004004) ec48090_3697_1_76 (ec48090_3697_1_298 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004004) ec48090_3697_1_76 (ec48090_3697_1_298 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_76 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004004) ec48090_3697_1_76 (ec48090_3697_1_298 p)

private theorem ec48090_3697_1_311 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004004) ec48090_3697_1_76 (ec48090_3697_1_298 p) ec48090_3697_1_76 (ec48090_3697_1_298 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004004) ec48090_3697_1_76 (ec48090_3697_1_298 p)

private theorem ec48090_3697_1_314 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004004) ec48090_3697_1_76 (ec48090_3697_1_298 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004004) ec48090_3697_1_76 (ec48090_3697_1_298 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_76 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004004) ec48090_3697_1_76 (ec48090_3697_1_298 p)

private theorem ec48090_3697_1_317 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_313 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_313 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48090_3697_1_313 p)

private theorem ec48090_3697_1_318 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec48090_3697_1_239 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1000) (ec48090_3697_1_47 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec48090_3697_1_239 p) (ec48090_3697_1_47 p) Bool.false (nat_lit 1000) (nat_lit 0) (ec48090_3697_1_229 p)

private theorem ec48090_3697_1_319 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec48090_3697_1_312 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_312 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_312 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec48090_3697_1_312 p))) (And (@LT.lt Real Real.instLT (ec48090_3697_1_312 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec48090_3697_1_312 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_312 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec48090_3697_1_312 p))) (@LE.le Real Real.instLE (ec48090_3697_1_312 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec48090_3697_1_312 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec48090_3697_1_312 p)

private theorem ec48090_3697_1_325 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_235 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_258 Q) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_235 p) → @LT.lt Real Real.instLT (ec48090_3697_1_258 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48090_3697_1_235 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_258 Q) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48090_3697_1_235 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec48090_3697_1_258 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_235 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_258 Q) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_235 p) → @LE.le Real Real.instLE (ec48090_3697_1_258 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_3697_1_235 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_258 Q) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_3697_1_235 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48090_3697_1_258 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_235 p) → @LE.le Real Real.instLE (ec48090_3697_1_235 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_258 Q) → @LE.le Real Real.instLE (ec48090_3697_1_258 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_235 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_258 Q)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_235 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_258 Q)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q)

private theorem ec48090_3697_1_328 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_235 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_258 Q) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_235 p) → @LE.le Real Real.instLE (ec48090_3697_1_258 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_3697_1_235 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_258 Q) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_3697_1_235 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48090_3697_1_258 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_235 p) → @LE.le Real Real.instLE (ec48090_3697_1_235 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_258 Q) → @LE.le Real Real.instLE (ec48090_3697_1_258 Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_235 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_258 Q)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_235 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_258 Q)))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (ec48090_3697_1_325 p Q).2.2.2.2

private theorem ec48090_3697_1_345 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205 ec48090_3697_1_2 ec48090_3697_1_138 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205 ec48090_3697_1_2 ec48090_3697_1_101 ec48090_3697_1_138 ec48090_3697_1_230

private theorem ec48090_3697_1_347 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_284 p) ec48090_3697_1_149 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_284 p) ec48090_3697_1_185 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_284 p) (Nat.add ec48090_3697_1_149 ec48090_3697_1_185) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48090_3697_1_284 p) ec48090_3697_1_149 ec48090_3697_1_185

private theorem ec48090_3697_1_360 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec48090_3697_1_184 (ec48090_3697_1_320 p)) (ec48090_3697_1_320 p) Bool.false (nat_lit 20) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48090_3697_1_184 (ec48090_3697_1_320 p) Bool.false (nat_lit 20) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 20))

private theorem ec48090_3697_1_367 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000000004) ec48090_3697_1_33 (ec48090_3697_1_175 p)) ec48090_3697_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_33 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3697_1_214 p (nat_lit 1) ec48090_3697_1_51 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000004)) (ec48090_3697_1_307 p)

private theorem ec48090_3697_1_385 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec48090_3697_1_45 (ec48090_3697_1_249 p) ec48090_3697_1_6 (ec48090_3697_1_132 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec48090_3697_1_45 (ec48090_3697_1_249 p) ec48090_3697_1_6 (ec48090_3697_1_190 p) (ec48090_3697_1_132 p) (ec48090_3697_1_262 p)

private theorem ec48090_3697_1_391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (ec48090_3697_1_359 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_178 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_359 p) (ec48090_3697_1_178 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_3697_1_359 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48090_3697_1_178 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_359 p) (ec48090_3697_1_178 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_359 p) → @LE.le Real Real.instLE (ec48090_3697_1_359 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_359 p) (ec48090_3697_1_178 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_178 p) → @LE.le Real Real.instLE (ec48090_3697_1_178 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_359 p) (ec48090_3697_1_178 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_359 p) (ec48090_3697_1_178 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_359 p) (ec48090_3697_1_178 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_359 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_178 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_359 p) (ec48090_3697_1_178 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_359 p) (ec48090_3697_1_178 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_359 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_178 p)))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec48090_3697_1_359 p) (ec48090_3697_1_178 p)).2.2.2.2.2.2

private theorem ec48090_3697_1_413 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48090_3697_1_85 (ec48090_3697_1_255 p) ec48090_3697_1_31 (ec48090_3697_1_236 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3697_1_275 p ec48090_3697_1_31 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec48090_3697_1_236 p) (ec48090_3697_1_279 p)

private theorem ec48090_3697_1_414 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48090_3697_1_85 (ec48090_3697_1_255 p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_85 ec48090_3697_1_31) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3697_1_269 p ec48090_3697_1_31 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec48090_3697_1_236 p) (ec48090_3697_1_279 p)

private theorem ec48090_3697_1_415 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48090_3697_1_82 (ec48090_3697_1_256 p) ec48090_3697_1_42 (ec48090_3697_1_231 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3697_1_274 p ec48090_3697_1_42 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec48090_3697_1_231 p) (ec48090_3697_1_278 p)

private theorem ec48090_3697_1_438 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec48090_3697_1_37 (ec48090_3697_1_267 p) ec48090_3697_1_11 (ec48090_3697_1_130 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4004) ec48090_3697_1_37 (ec48090_3697_1_267 p) ec48090_3697_1_11 (ec48090_3697_1_239 p) (ec48090_3697_1_130 p) (ec48090_3697_1_285 p)

private theorem ec48090_3697_1_440 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec48090_3697_1_37 (ec48090_3697_1_267 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_239 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_37 ec48090_3697_1_11) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3697_1_288 p ec48090_3697_1_11 (ec48090_3697_1_239 p) (ec48090_3697_1_130 p) (ec48090_3697_1_285 p)

private theorem ec48090_3697_1_448 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec48090_3697_1_46 (ec48090_3697_1_447 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec48090_3697_1_46 (ec48090_3697_1_447 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_46 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 84) ec48090_3697_1_46 (ec48090_3697_1_447 p)

private theorem ec48090_3697_1_450 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec48090_3697_1_46 (ec48090_3697_1_447 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec48090_3697_1_46 (ec48090_3697_1_447 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_46 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 84) ec48090_3697_1_46 (ec48090_3697_1_447 p)

private theorem ec48090_3697_1_451 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec48090_3697_1_46 (ec48090_3697_1_447 p) ec48090_3697_1_46 (ec48090_3697_1_447 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 84) ec48090_3697_1_46 (ec48090_3697_1_447 p)

private theorem ec48090_3697_1_453 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004004) ec48090_3697_1_76 (ec48090_3697_1_298 p) ec48090_3697_1_36 (ec48090_3697_1_194 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3697_1_309 p ec48090_3697_1_36 (ec48090_3697_1_239 p) (ec48090_3697_1_194 p) (ec48090_3697_1_311 p)

private theorem ec48090_3697_1_455 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (ec48090_3697_1_400 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_304 p Q) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_400 p) (ec48090_3697_1_304 p Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_3697_1_400 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48090_3697_1_304 p Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_400 p) (ec48090_3697_1_304 p Q))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_400 p) → @LE.le Real Real.instLE (ec48090_3697_1_400 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_400 p) (ec48090_3697_1_304 p Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_304 p Q) → @LE.le Real Real.instLE (ec48090_3697_1_304 p Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_400 p) (ec48090_3697_1_304 p Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_400 p) (ec48090_3697_1_304 p Q)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_400 p) (ec48090_3697_1_304 p Q))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_400 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_304 p Q)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_400 p) (ec48090_3697_1_304 p Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_400 p) (ec48090_3697_1_304 p Q))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_400 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_304 p Q)))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec48090_3697_1_400 p) (ec48090_3697_1_304 p Q)).2.2.2.2.2.2

private theorem ec48090_3697_1_457 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec48090_3697_1_315 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec48090_3697_1_295 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec48090_3697_1_315 p) (ec48090_3697_1_295 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48090_3697_1_51 (ec48090_3697_1_295 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec48090_3697_1_467 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec48090_3697_1_37 (ec48090_3697_1_267 p)) (ec48090_3697_1_47 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_37 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3697_1_287 p (nat_lit 1) (ec48090_3697_1_47 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec48090_3697_1_438 p)

private theorem ec48090_3697_1_469 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48090_3697_1_82 (ec48090_3697_1_256 p) ec48090_3697_1_14 (ec48090_3697_1_189 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3697_1_274 p ec48090_3697_1_14 ec48090_3697_1_51 (ec48090_3697_1_189 p) (ec48090_3697_1_415 p)

private theorem ec48090_3697_1_470 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48090_3697_1_85 (ec48090_3697_1_255 p) ec48090_3697_1_3 (ec48090_3697_1_188 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3697_1_275 p ec48090_3697_1_3 ec48090_3697_1_51 (ec48090_3697_1_188 p) (ec48090_3697_1_413 p)

private theorem ec48090_3697_1_511 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004004) ec48090_3697_1_76 (ec48090_3697_1_298 p) ec48090_3697_1_8 ec48090_3697_1_139 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec48090_3697_1_309 p ec48090_3697_1_8 (ec48090_3697_1_47 p) ec48090_3697_1_139 (ec48090_3697_1_453 p)

private theorem ec48090_3697_1_540 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q → @LT.lt (ec48090_3697_1_72 ec48090_3697_1_169) Real.instLT (@OfNat.ofNat (ec48090_3697_1_72 ec48090_3697_1_169) (nat_lit 0) (@Zero.toOfNat0 (ec48090_3697_1_72 ec48090_3697_1_169) Real.instZero)) (ec48090_3697_1_265 Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q) ↦ @And.left (@LT.lt (ec48090_3697_1_72 ec48090_3697_1_169) Real.instLT (@OfNat.ofNat (ec48090_3697_1_72 ec48090_3697_1_169) (nat_lit 0) (@Zero.toOfNat0 (ec48090_3697_1_72 ec48090_3697_1_169) Real.instZero)) (ec48090_3697_1_265 Q)) (@Membership.mem (ec48090_3697_1_72 ec48090_3697_1_170) (Set Real) (@Set.instMembership Real) (@Set.Ioo Real Real.instPreorder (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo (ec48090_3697_1_7 p c)) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.hi (ec48090_3697_1_7 p c))) (@HDiv.hDiv (ec48090_3697_1_72 ec48090_3697_1_170) (ec48090_3697_1_72 ec48090_3697_1_169) (ec48090_3697_1_72 ec48090_3697_1_170) (@instHDiv (ec48090_3697_1_72 ec48090_3697_1_170) (@DivInvMonoid.toDiv (ec48090_3697_1_72 ec48090_3697_1_170) Real.instDivInvMonoid)) (ec48090_3697_1_225 Q ec48090_3697_1_170) (ec48090_3697_1_265 Q))) h

private theorem ec48090_3697_1_562 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec48090_3697_1_46 (ec48090_3697_1_447 p) ec48090_3697_1_18 (ec48090_3697_1_327 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 84) ec48090_3697_1_46 (ec48090_3697_1_447 p) ec48090_3697_1_18 (ec48090_3697_1_361 p) (ec48090_3697_1_327 p) (ec48090_3697_1_451 p)

private theorem ec48090_3697_1_565 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_284 p) (Nat.add ec48090_3697_1_116 ec48090_3697_1_127) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48090_3697_1_284 p) (ec48090_3697_1_78 p) (ec48090_3697_1_239 p) ec48090_3697_1_116 ec48090_3697_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48090_3697_1_284 p) (ec48090_3697_1_47 p) ec48090_3697_1_71 (nat_lit 1000) (ec48090_3697_1_288 p (nat_lit 1) (ec48090_3697_1_47 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec48090_3697_1_438 p))) (ec48090_3697_1_287 p ec48090_3697_1_11 (ec48090_3697_1_239 p) (ec48090_3697_1_130 p) (ec48090_3697_1_285 p)) (ec48090_3697_1_318 p)

private theorem ec48090_3697_1_578 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_3697_1_101 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec48090_3697_1_34 ec48090_3697_1_205 (Nat.add ec48090_3697_1_148 ec48090_3697_1_179) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_3697_1_101 (nat_lit 0) (ec48090_3697_1_49 ec48090_3697_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec48090_3697_1_233) (ec48090_3697_1_238 ec48090_3697_1_2 ec48090_3697_1_101 ec48090_3697_1_138 ec48090_3697_1_230) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48090_3697_1_233 ec48090_3697_1_148 ec48090_3697_1_179 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48090_3697_1_233 ec48090_3697_1_110 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48090_3697_1_233 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_3697_1_51 (nat_lit 0) ec48090_3697_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec48090_3697_1_233) (ec48090_3697_1_237 (nat_lit 1) ec48090_3697_1_51 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec48090_3697_1_345) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48090_3697_1_233 ec48090_3697_1_99 ec48090_3697_1_101 ec48090_3697_1_120 ec48090_3697_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48090_3697_1_233 ec48090_3697_1_51 ec48090_3697_1_79 (nat_lit 1000000) (ec48090_3697_1_238 (nat_lit 1) ec48090_3697_1_51 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec48090_3697_1_345)) (ec48090_3697_1_237 ec48090_3697_1_2 ec48090_3697_1_101 ec48090_3697_1_138 ec48090_3697_1_230) ec48090_3697_1_206))

private theorem ec48090_3697_1_580 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_47 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_3697_1_101 (ec48090_3697_1_47 p) ec48090_3697_1_578 (ec48090_3697_1_133 p)

private theorem ec48090_3697_1_582 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_43 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_47 p) (ec48090_3697_1_43 p) (ec48090_3697_1_580 p) (ec48090_3697_1_92 p)

private theorem ec48090_3697_1_586 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_198 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_197 p) (ec48090_3697_1_198 p) ((ec48090_3697_1_167 p).1 (ec48090_3697_1_582 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec48090_3697_1_198 p) (ec48090_3697_1_197 p) (ec48090_3697_1_102 p))

private theorem ec48090_3697_1_588 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_41 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_198 p) (ec48090_3697_1_41 p) (ec48090_3697_1_586 p) (ec48090_3697_1_218 p)

private theorem ec48090_3697_1_614 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_239 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4004) ec48090_3697_1_37 (ec48090_3697_1_267 p) ec48090_3697_1_240 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_239 p) (nat_lit 0) ec48090_3697_1_107 (ec48090_3697_1_290 p) (ec48090_3697_1_440 p) (nat_lit 0) ((by decide +kernel)) (ec48090_3697_1_347 p Bool.true Bool.false (ec48090_3697_1_302 p Bool.true (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48090_3697_1_284 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_47 p) (nat_lit 0) ec48090_3697_1_68 (ec48090_3697_1_291 p) (ec48090_3697_1_467 p) (ec48090_3697_1_580 p))) (ec48090_3697_1_565 p))

private theorem ec48090_3697_1_623 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1138184144) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1138184144) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1138184144) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)

private theorem ec48090_3697_1_624 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1138184144) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1138184144) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1138184144) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)

private theorem ec48090_3697_1_625 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1138184144) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1138184144) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1138184144) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)

private theorem ec48090_3697_1_627 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)

private theorem ec48090_3697_1_628 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48090_3697_1_626 p Q)

private theorem ec48090_3697_1_629 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48090_3697_1_626 p Q)

private theorem ec48090_3697_1_630 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48090_3697_1_626 p Q)

private theorem ec48090_3697_1_631 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48090_3697_1_626 p Q)

private theorem ec48090_3697_1_632 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48090_3697_1_626 p Q)

private theorem ec48090_3697_1_633 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48090_3697_1_626 p Q)

private theorem ec48090_3697_1_634 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48090_3697_1_626 p Q)

private theorem ec48090_3697_1_635 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48090_3697_1_626 p Q)

private theorem ec48090_3697_1_636 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48090_3697_1_626 p Q)

private theorem ec48090_3697_1_637 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48090_3697_1_626 p Q)

private theorem ec48090_3697_1_638 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3697_1_27) ec48090_3697_1_416 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48090_3697_1_27)) (Nat.mul n ec48090_3697_1_416) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_630 p Q ec48090_3697_1_27 ec48090_3697_1_416

private theorem ec48090_3697_1_639 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) ec48090_3697_1_27 ec48090_3697_1_417 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48090_3697_1_27) (Nat.mul n ec48090_3697_1_417) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_636 p Q ec48090_3697_1_27 ec48090_3697_1_417

private theorem ec48090_3697_1_640 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3697_1_29) ec48090_3697_1_418 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48090_3697_1_29)) (Nat.mul n ec48090_3697_1_418) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_630 p Q ec48090_3697_1_29 ec48090_3697_1_418

private theorem ec48090_3697_1_642 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_41 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec48090_3697_1_122 p).1 (ec48090_3697_1_588 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_239 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec48090_3697_1_614 p) (ec48090_3697_1_19 p))

private theorem ec48090_3697_1_643 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_164 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec48090_3697_1_82 (ec48090_3697_1_256 p) (Nat.add ec48090_3697_1_160 ec48090_3697_1_282) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_164 p) (nat_lit 0) (ec48090_3697_1_100 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48090_3697_1_271 p)) (ec48090_3697_1_277 p (nat_lit 1) (ec48090_3697_1_164 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec48090_3697_1_469 p)) (nat_lit 0) ((by decide +kernel)) (ec48090_3697_1_280 p ec48090_3697_1_160 ec48090_3697_1_282 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48090_3697_1_271 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_3697_1_51 (nat_lit 0) ec48090_3697_1_135 (ec48090_3697_1_281 p) (ec48090_3697_1_270 p ec48090_3697_1_14 ec48090_3697_1_51 (ec48090_3697_1_189 p) (ec48090_3697_1_415 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec48090_3697_1_280 p ec48090_3697_1_166 ec48090_3697_1_246 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48090_3697_1_271 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (nat_lit 0) ec48090_3697_1_159 (ec48090_3697_1_281 p) (ec48090_3697_1_270 p ec48090_3697_1_42 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec48090_3697_1_231 p) (ec48090_3697_1_278 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_239 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4004) ec48090_3697_1_37 (ec48090_3697_1_267 p) ec48090_3697_1_240 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_239 p) (nat_lit 0) ec48090_3697_1_107 (ec48090_3697_1_290 p) (ec48090_3697_1_440 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec48090_3697_1_347 p Bool.false Bool.false (ec48090_3697_1_302 p Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48090_3697_1_284 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_47 p) (nat_lit 0) ec48090_3697_1_68 (ec48090_3697_1_291 p) (ec48090_3697_1_467 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)).1)) (ec48090_3697_1_565 p))) (ec48090_3697_1_19 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48090_3697_1_271 p) (ec48090_3697_1_106 p) (ec48090_3697_1_164 p) ec48090_3697_1_216 ec48090_3697_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48090_3697_1_271 p) ec48090_3697_1_51 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_3697_1_141 ec48090_3697_1_157 (ec48090_3697_1_277 p ec48090_3697_1_14 ec48090_3697_1_51 (ec48090_3697_1_189 p) (ec48090_3697_1_415 p)) (ec48090_3697_1_277 p ec48090_3697_1_42 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec48090_3697_1_231 p) (ec48090_3697_1_278 p))) (ec48090_3697_1_270 p (nat_lit 1) (ec48090_3697_1_164 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec48090_3697_1_469 p)) (ec48090_3697_1_117 p))))

private theorem ec48090_3697_1_644 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_235 p) (ec48090_3697_1_258 Q)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q) ↦ (ec48090_3697_1_325 p Q).1 ((ec48090_3697_1_209 p).1 (ec48090_3697_1_642 p)) (ec48090_3697_1_540 p c Q h)

private theorem ec48090_3697_1_645 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_164 p) (ec48090_3697_1_258 Q)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q) ↦ (ec48090_3697_1_299 p Q).1 (ec48090_3697_1_643 p) (ec48090_3697_1_540 p c Q h)

private theorem ec48090_3697_1_648 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_326 (ec48090_3697_1_619 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_326 (ec48090_3697_1_234 p) (ec48090_3697_1_619 p Q) (ec48090_3697_1_627 p Q)

private theorem ec48090_3697_1_650 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_245 p) ec48090_3697_1_341 → @Eq Real (ec48090_3697_1_234 p) (ec48090_3697_1_245 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_443 ec48090_3697_1_341) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_633 p Q (ec48090_3697_1_234 p) (ec48090_3697_1_245 p) ec48090_3697_1_443 ec48090_3697_1_341 (ec48090_3697_1_625 p Q ec48090_3697_1_326 (ec48090_3697_1_234 p) (ec48090_3697_1_619 p Q) (ec48090_3697_1_627 p Q))

private theorem ec48090_3697_1_651 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_646 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_647 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_646 ec48090_3697_1_647) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_646 ec48090_3697_1_647

private theorem ec48090_3697_1_652 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) ec48090_3697_1_649 Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1138184144) ec48090_3697_1_329 ec48090_3697_1_649) Bool.true → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_649

private theorem ec48090_3697_1_653 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_646 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_647 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_646 ec48090_3697_1_647) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_651 p Q Bool.true

private theorem ec48090_3697_1_654 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_646 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_647 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_646 ec48090_3697_1_647) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_653 p Q Bool.true

private theorem ec48090_3697_1_655 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_323 (ec48090_3697_1_618 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_323 ec48090_3697_1_20 (ec48090_3697_1_618 p Q) (ec48090_3697_1_648 p Q)

private theorem ec48090_3697_1_656 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) ec48090_3697_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_323) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_323 ec48090_3697_1_20 (ec48090_3697_1_618 p Q) (ec48090_3697_1_648 p Q)

private theorem ec48090_3697_1_657 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3697_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_323) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_323 ec48090_3697_1_20 (ec48090_3697_1_618 p Q) (ec48090_3697_1_648 p Q)

private theorem ec48090_3697_1_658 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_66 ec48090_3697_1_29) ec48090_3697_1_508 → @Eq Real ec48090_3697_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_66 ec48090_3697_1_29) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_441 ec48090_3697_1_508) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_633 p Q ec48090_3697_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_66 ec48090_3697_1_29) ec48090_3697_1_441 ec48090_3697_1_508 (ec48090_3697_1_657 p Q)

private theorem ec48090_3697_1_659 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_70 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_321) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_321 (ec48090_3697_1_70 p) (ec48090_3697_1_617 p Q) (ec48090_3697_1_655 p Q)

private theorem ec48090_3697_1_660 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_321 (ec48090_3697_1_617 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_321 (ec48090_3697_1_70 p) (ec48090_3697_1_617 p Q) (ec48090_3697_1_655 p Q)

private theorem ec48090_3697_1_661 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_70 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_321) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_321 (ec48090_3697_1_70 p) (ec48090_3697_1_617 p Q) (ec48090_3697_1_655 p Q)

private theorem ec48090_3697_1_662 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3697_1_24) ec48090_3697_1_376 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_70 p) ec48090_3697_1_24)) (Nat.add ec48090_3697_1_437 ec48090_3697_1_376) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_629 p Q (ec48090_3697_1_70 p) ec48090_3697_1_24 ec48090_3697_1_437 ec48090_3697_1_376 (ec48090_3697_1_661 p Q)

private theorem ec48090_3697_1_663 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_87 p) ec48090_3697_1_387 → @LE.le Real Real.instLE (ec48090_3697_1_70 p) (ec48090_3697_1_87 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_437 ec48090_3697_1_387) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_637 p Q (ec48090_3697_1_70 p) (ec48090_3697_1_87 p) ec48090_3697_1_437 ec48090_3697_1_387 (ec48090_3697_1_661 p Q)

private theorem ec48090_3697_1_664 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) ec48090_3697_1_20 ec48090_3697_1_442 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_70 p) ec48090_3697_1_20) (Nat.add ec48090_3697_1_436 ec48090_3697_1_442) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_631 p Q (ec48090_3697_1_70 p) ec48090_3697_1_20 ec48090_3697_1_436 ec48090_3697_1_442 (ec48090_3697_1_659 p Q)

private theorem ec48090_3697_1_665 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_316 (ec48090_3697_1_616 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_316 (ec48090_3697_1_224 p) (ec48090_3697_1_616 p Q) (ec48090_3697_1_660 p Q)

private theorem ec48090_3697_1_666 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_224 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_316) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_316 (ec48090_3697_1_224 p) (ec48090_3697_1_616 p Q) (ec48090_3697_1_660 p Q)

private theorem ec48090_3697_1_667 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_224 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_316) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_316 (ec48090_3697_1_224 p) (ec48090_3697_1_616 p Q) (ec48090_3697_1_660 p Q)

private theorem ec48090_3697_1_668 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_234 p) ec48090_3697_1_444 → @Eq Real (ec48090_3697_1_224 p) (ec48090_3697_1_234 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_434 ec48090_3697_1_444) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_633 p Q (ec48090_3697_1_224 p) (ec48090_3697_1_234 p) ec48090_3697_1_434 ec48090_3697_1_444 (ec48090_3697_1_666 p Q)

private theorem ec48090_3697_1_669 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_199 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_308) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_308 (ec48090_3697_1_199 p) (ec48090_3697_1_615 p Q) (ec48090_3697_1_665 p Q)

private theorem ec48090_3697_1_670 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_199 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_308) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_308 (ec48090_3697_1_199 p) (ec48090_3697_1_615 p Q) (ec48090_3697_1_665 p Q)

private theorem ec48090_3697_1_671 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_308 (ec48090_3697_1_615 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_308 (ec48090_3697_1_199 p) (ec48090_3697_1_615 p Q) (ec48090_3697_1_665 p Q)

private theorem ec48090_3697_1_672 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_224 p) ec48090_3697_1_435 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_199 p) (ec48090_3697_1_224 p)) (Nat.add ec48090_3697_1_432 ec48090_3697_1_435) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_631 p Q (ec48090_3697_1_199 p) (ec48090_3697_1_224 p) ec48090_3697_1_432 ec48090_3697_1_435 (ec48090_3697_1_669 p Q)

private theorem ec48090_3697_1_673 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_95 p ec48090_3697_1_20) ec48090_3697_1_520 → @Eq Real (ec48090_3697_1_199 p) (ec48090_3697_1_95 p ec48090_3697_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_431 ec48090_3697_1_520) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_633 p Q (ec48090_3697_1_199 p) (ec48090_3697_1_95 p ec48090_3697_1_20) ec48090_3697_1_431 ec48090_3697_1_520 (ec48090_3697_1_670 p Q)

private theorem ec48090_3697_1_674 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_294 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_305) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_305 (ec48090_3697_1_294 p) (ec48090_3697_1_613 p Q) (ec48090_3697_1_671 p Q)

private theorem ec48090_3697_1_675 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_305 (ec48090_3697_1_613 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_305 (ec48090_3697_1_294 p) (ec48090_3697_1_613 p Q) (ec48090_3697_1_671 p Q)

private theorem ec48090_3697_1_676 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_294 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_305) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_305 (ec48090_3697_1_294 p) (ec48090_3697_1_613 p Q) (ec48090_3697_1_671 p Q)

private theorem ec48090_3697_1_677 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_224 p) (ec48090_3697_1_234 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_434 ec48090_3697_1_444) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_668 p Q (ec48090_3697_1_624 p Q ec48090_3697_1_326 (ec48090_3697_1_234 p) (ec48090_3697_1_619 p Q) (ec48090_3697_1_627 p Q))

private theorem ec48090_3697_1_678 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_434 ec48090_3697_1_444) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_677 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec48090_3697_1_220 p) (ec48090_3697_1_226 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec48090_3697_1_163 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))

private theorem ec48090_3697_1_679 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_70 p) ec48090_3697_1_20) (Nat.add ec48090_3697_1_436 ec48090_3697_1_442) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_664 p Q (ec48090_3697_1_656 p Q)

private theorem ec48090_3697_1_680 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_294 p))) ec48090_3697_1_429 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec48090_3697_1_626 p Q) (ec48090_3697_1_294 p) ec48090_3697_1_429 (ec48090_3697_1_674 p Q)

private theorem ec48090_3697_1_681 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_199 p) (ec48090_3697_1_224 p)) ec48090_3697_1_518 → @Eq Real (ec48090_3697_1_294 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_199 p) (ec48090_3697_1_224 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_430 ec48090_3697_1_518) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_633 p Q (ec48090_3697_1_294 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_199 p) (ec48090_3697_1_224 p)) ec48090_3697_1_430 ec48090_3697_1_518 (ec48090_3697_1_676 p Q)

private theorem ec48090_3697_1_682 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 255)) ec48090_3697_1_521) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_521 Bool.false (nat_lit 255) (ec48090_3697_1_678 p Q)

private theorem ec48090_3697_1_683 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_303 (ec48090_3697_1_612 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_303 (ec48090_3697_1_297 p) (ec48090_3697_1_612 p Q) (ec48090_3697_1_675 p Q)

private theorem ec48090_3697_1_684 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_297 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_303) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_303 (ec48090_3697_1_297 p) (ec48090_3697_1_612 p Q) (ec48090_3697_1_675 p Q)

private theorem ec48090_3697_1_685 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_297 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_303) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_303 (ec48090_3697_1_297 p) (ec48090_3697_1_612 p Q) (ec48090_3697_1_675 p Q)

private theorem ec48090_3697_1_686 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_297 p) ec48090_3697_1_427 → @Eq Real (ec48090_3697_1_297 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_294 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_429 ec48090_3697_1_427) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_628 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_294 p)) (ec48090_3697_1_297 p) ec48090_3697_1_429 ec48090_3697_1_427 (ec48090_3697_1_680 p Q)

private theorem ec48090_3697_1_687 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_322 p) ec48090_3697_1_411 → @Eq Real (ec48090_3697_1_322 p) (ec48090_3697_1_297 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_424 ec48090_3697_1_411) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_628 p Q (ec48090_3697_1_297 p) (ec48090_3697_1_322 p) ec48090_3697_1_424 ec48090_3697_1_411 (ec48090_3697_1_684 p Q)

private theorem ec48090_3697_1_688 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) ec48090_3697_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_301) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_301 ec48090_3697_1_29 (ec48090_3697_1_610 p Q) (ec48090_3697_1_683 p Q)

private theorem ec48090_3697_1_689 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3697_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_301) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_301 ec48090_3697_1_29 (ec48090_3697_1_610 p Q) (ec48090_3697_1_683 p Q)

private theorem ec48090_3697_1_690 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_301 (ec48090_3697_1_610 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_301 ec48090_3697_1_29 (ec48090_3697_1_610 p Q) (ec48090_3697_1_683 p Q)

private theorem ec48090_3697_1_691 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48090_3697_1_29) (Nat.mul (nat_lit 256) ec48090_3697_1_420) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_636 p Q ec48090_3697_1_29 ec48090_3697_1_420 (nat_lit 256) (ec48090_3697_1_688 p Q)

private theorem ec48090_3697_1_692 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_3697_1_29)) (Nat.mul (nat_lit 6) ec48090_3697_1_418) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_640 p Q (nat_lit 6) (ec48090_3697_1_689 p Q)

private theorem ec48090_3697_1_693 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_3697_1_29)) (Nat.mul (nat_lit 3) ec48090_3697_1_418) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_640 p Q (nat_lit 3) (ec48090_3697_1_689 p Q)

private theorem ec48090_3697_1_694 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_300 (ec48090_3697_1_609 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_300 ec48090_3697_1_27 (ec48090_3697_1_609 p Q) (ec48090_3697_1_690 p Q)

private theorem ec48090_3697_1_695 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3697_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_300) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_300 ec48090_3697_1_27 (ec48090_3697_1_609 p Q) (ec48090_3697_1_690 p Q)

private theorem ec48090_3697_1_696 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) ec48090_3697_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_300) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_300 ec48090_3697_1_27 (ec48090_3697_1_609 p Q) (ec48090_3697_1_690 p Q)

private theorem ec48090_3697_1_697 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) ec48090_3697_1_23 ec48090_3697_1_381 → @Eq Real ec48090_3697_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_3697_1_29) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_425 ec48090_3697_1_381) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_628 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_3697_1_29) ec48090_3697_1_23 ec48090_3697_1_425 ec48090_3697_1_381 (ec48090_3697_1_692 p Q)

private theorem ec48090_3697_1_698 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) ec48090_3697_1_26 ec48090_3697_1_383 → @Eq Real ec48090_3697_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_3697_1_29) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_428 ec48090_3697_1_383) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_628 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_3697_1_29) ec48090_3697_1_26 ec48090_3697_1_428 ec48090_3697_1_383 (ec48090_3697_1_693 p Q)

private theorem ec48090_3697_1_699 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec48090_3697_1_27) (Nat.mul (nat_lit 1) ec48090_3697_1_417) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_639 p Q (nat_lit 1) (ec48090_3697_1_696 p Q)

private theorem ec48090_3697_1_700 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_3697_1_27)) (Nat.mul (nat_lit 3) ec48090_3697_1_416) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_638 p Q (nat_lit 3) (ec48090_3697_1_695 p Q)

private theorem ec48090_3697_1_701 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec48090_3697_1_27) (Nat.mul (nat_lit 2) ec48090_3697_1_417) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_639 p Q (nat_lit 2) (ec48090_3697_1_696 p Q)

private theorem ec48090_3697_1_702 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_3697_1_27)) (Nat.mul (nat_lit 6) ec48090_3697_1_416) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_638 p Q (nat_lit 6) (ec48090_3697_1_695 p Q)

private theorem ec48090_3697_1_703 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_296 (ec48090_3697_1_608 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_296 (ec48090_3697_1_322 p) (ec48090_3697_1_608 p Q) (ec48090_3697_1_694 p Q)

private theorem ec48090_3697_1_704 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_322 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_296) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_296 (ec48090_3697_1_322 p) (ec48090_3697_1_608 p Q) (ec48090_3697_1_694 p Q)

private theorem ec48090_3697_1_705 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_322 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_296) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_296 (ec48090_3697_1_322 p) (ec48090_3697_1_608 p Q) (ec48090_3697_1_694 p Q)

private theorem ec48090_3697_1_706 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3697_1_23) ec48090_3697_1_382 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_60 ec48090_3697_1_23)) (Nat.add ec48090_3697_1_422 ec48090_3697_1_382) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_629 p Q ec48090_3697_1_60 ec48090_3697_1_23 ec48090_3697_1_422 ec48090_3697_1_382 (ec48090_3697_1_702 p Q)

private theorem ec48090_3697_1_707 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3697_1_26) ec48090_3697_1_384 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_53 ec48090_3697_1_26)) (Nat.add ec48090_3697_1_419 ec48090_3697_1_384) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_629 p Q ec48090_3697_1_53 ec48090_3697_1_26 ec48090_3697_1_419 ec48090_3697_1_384 (ec48090_3697_1_700 p Q)

private theorem ec48090_3697_1_708 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) ec48090_3697_1_29 ec48090_3697_1_420 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_55 ec48090_3697_1_29) (Nat.add ec48090_3697_1_423 ec48090_3697_1_420) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_631 p Q ec48090_3697_1_55 ec48090_3697_1_29 ec48090_3697_1_423 ec48090_3697_1_420 (ec48090_3697_1_701 p Q)

private theorem ec48090_3697_1_709 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) ec48090_3697_1_29 ec48090_3697_1_420 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_66 ec48090_3697_1_29) (Nat.add ec48090_3697_1_421 ec48090_3697_1_420) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_631 p Q ec48090_3697_1_66 ec48090_3697_1_29 ec48090_3697_1_421 ec48090_3697_1_420 (ec48090_3697_1_699 p Q)

private theorem ec48090_3697_1_710 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_199 p) (ec48090_3697_1_224 p)) (Nat.add ec48090_3697_1_432 ec48090_3697_1_435) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_672 p Q (ec48090_3697_1_667 p Q)

private theorem ec48090_3697_1_711 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) ec48090_3697_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_292) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_292 ec48090_3697_1_30 (ec48090_3697_1_607 p Q) (ec48090_3697_1_703 p Q)

private theorem ec48090_3697_1_712 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_292 (ec48090_3697_1_607 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_292 ec48090_3697_1_30 (ec48090_3697_1_607 p Q) (ec48090_3697_1_703 p Q)

private theorem ec48090_3697_1_713 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3697_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_292) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_292 ec48090_3697_1_30 (ec48090_3697_1_607 p Q) (ec48090_3697_1_703 p Q)

private theorem ec48090_3697_1_714 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_55 ec48090_3697_1_29) ec48090_3697_1_509 → @Eq Real ec48090_3697_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_55 ec48090_3697_1_29) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_409 ec48090_3697_1_509) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_633 p Q ec48090_3697_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_55 ec48090_3697_1_29) ec48090_3697_1_409 ec48090_3697_1_509 (ec48090_3697_1_713 p Q)

private theorem ec48090_3697_1_715 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_324 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_286) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_286 (ec48090_3697_1_324 p) (ec48090_3697_1_605 p Q) (ec48090_3697_1_712 p Q)

private theorem ec48090_3697_1_716 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_286 (ec48090_3697_1_605 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_286 (ec48090_3697_1_324 p) (ec48090_3697_1_605 p Q) (ec48090_3697_1_712 p Q)

private theorem ec48090_3697_1_717 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_324 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_286) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_286 (ec48090_3697_1_324 p) (ec48090_3697_1_605 p Q) (ec48090_3697_1_712 p Q)

private theorem ec48090_3697_1_718 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) ec48090_3697_1_30 ec48090_3697_1_410 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_324 p) ec48090_3697_1_30) (Nat.add ec48090_3697_1_408 ec48090_3697_1_410) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_631 p Q (ec48090_3697_1_324 p) ec48090_3697_1_30 ec48090_3697_1_408 ec48090_3697_1_410 (ec48090_3697_1_717 p Q)

private theorem ec48090_3697_1_719 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_322 p)) ec48090_3697_1_412 → @Eq Real (ec48090_3697_1_324 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_322 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_407 ec48090_3697_1_412) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_633 p Q (ec48090_3697_1_324 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_322 p)) ec48090_3697_1_407 ec48090_3697_1_412 (ec48090_3697_1_715 p Q)

private theorem ec48090_3697_1_720 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_283 (ec48090_3697_1_603 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_283 (ec48090_3697_1_22 p) (ec48090_3697_1_603 p Q) (ec48090_3697_1_716 p Q)

private theorem ec48090_3697_1_721 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_22 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_283) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_283 (ec48090_3697_1_22 p) (ec48090_3697_1_603 p Q) (ec48090_3697_1_716 p Q)

private theorem ec48090_3697_1_722 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_22 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_283) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_283 (ec48090_3697_1_22 p) (ec48090_3697_1_603 p Q) (ec48090_3697_1_716 p Q)

private theorem ec48090_3697_1_723 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_199 p) (ec48090_3697_1_95 p ec48090_3697_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_431 ec48090_3697_1_520) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_673 p Q (ec48090_3697_1_679 p Q)

private theorem ec48090_3697_1_724 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_431 ec48090_3697_1_520) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_723 p Q ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec48090_3697_1_187 p) (ec48090_3697_1_47 p) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48090_3697_1_104 (ec48090_3697_1_47 p) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))) ((by decide +kernel))).1 (ec48090_3697_1_580 p))

private theorem ec48090_3697_1_725 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec48090_3697_1_22 p)) (Nat.mul (nat_lit 4) ec48090_3697_1_404) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_636 p Q (ec48090_3697_1_22 p) ec48090_3697_1_404 (nat_lit 4) (ec48090_3697_1_721 p Q)

private theorem ec48090_3697_1_726 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) ec48090_3697_1_201 ec48090_3697_1_340 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_22 p) ec48090_3697_1_201) (Nat.add ec48090_3697_1_404 ec48090_3697_1_340) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_631 p Q (ec48090_3697_1_22 p) ec48090_3697_1_201 ec48090_3697_1_404 ec48090_3697_1_340 (ec48090_3697_1_721 p Q)

private theorem ec48090_3697_1_727 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_84 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_272) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_272 (ec48090_3697_1_84 p) (ec48090_3697_1_601 p Q) (ec48090_3697_1_720 p Q)

private theorem ec48090_3697_1_728 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_272 (ec48090_3697_1_601 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_272 (ec48090_3697_1_84 p) (ec48090_3697_1_601 p Q) (ec48090_3697_1_720 p Q)

private theorem ec48090_3697_1_729 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_84 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_272) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_272 (ec48090_3697_1_84 p) (ec48090_3697_1_601 p Q) (ec48090_3697_1_720 p Q)

private theorem ec48090_3697_1_730 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 255)) ec48090_3697_1_554) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_554 Bool.false (nat_lit 255) (ec48090_3697_1_724 p Q)

private theorem ec48090_3697_1_731 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) ec48090_3697_1_25 ec48090_3697_1_350 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_84 p) ec48090_3697_1_25) (Nat.add ec48090_3697_1_402 ec48090_3697_1_350) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_631 p Q (ec48090_3697_1_84 p) ec48090_3697_1_25 ec48090_3697_1_402 ec48090_3697_1_350 (ec48090_3697_1_729 p Q)

private theorem ec48090_3697_1_732 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_22 p)) ec48090_3697_1_405 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_84 p) (ec48090_3697_1_22 p))) (Nat.add ec48090_3697_1_401 ec48090_3697_1_405) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_629 p Q (ec48090_3697_1_84 p) (ec48090_3697_1_22 p) ec48090_3697_1_401 ec48090_3697_1_405 (ec48090_3697_1_727 p Q)

private theorem ec48090_3697_1_733 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_268 (ec48090_3697_1_599 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_268 (ec48090_3697_1_173 p) (ec48090_3697_1_599 p Q) (ec48090_3697_1_728 p Q)

private theorem ec48090_3697_1_734 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_173 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_268) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_268 (ec48090_3697_1_173 p) (ec48090_3697_1_599 p Q) (ec48090_3697_1_728 p Q)

private theorem ec48090_3697_1_735 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_268) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_268 (ec48090_3697_1_173 p) (ec48090_3697_1_599 p Q) (ec48090_3697_1_728 p Q)

private theorem ec48090_3697_1_736 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_254 Q) ec48090_3697_1_364 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_173 p) (ec48090_3697_1_254 Q)) (Nat.add ec48090_3697_1_399 ec48090_3697_1_364) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_631 p Q (ec48090_3697_1_173 p) (ec48090_3697_1_254 Q) ec48090_3697_1_399 ec48090_3697_1_364 (ec48090_3697_1_734 p Q)

private theorem ec48090_3697_1_737 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_22 p) ec48090_3697_1_201) ec48090_3697_1_468 → @LE.le Real Real.instLE (ec48090_3697_1_173 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_22 p) ec48090_3697_1_201) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_398 ec48090_3697_1_468) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_637 p Q (ec48090_3697_1_173 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_22 p) ec48090_3697_1_201) ec48090_3697_1_398 ec48090_3697_1_468 (ec48090_3697_1_735 p Q)

private theorem ec48090_3697_1_738 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_266 (ec48090_3697_1_597 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_266 (ec48090_3697_1_195 p) (ec48090_3697_1_597 p Q) (ec48090_3697_1_733 p Q)

private theorem ec48090_3697_1_739 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_195 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_266) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_266 (ec48090_3697_1_195 p) (ec48090_3697_1_597 p Q) (ec48090_3697_1_733 p Q)

private theorem ec48090_3697_1_740 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_195 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_266) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_266 (ec48090_3697_1_195 p) (ec48090_3697_1_597 p Q) (ec48090_3697_1_733 p Q)

private theorem ec48090_3697_1_741 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_297 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_294 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_429 ec48090_3697_1_427) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_686 p Q (ec48090_3697_1_685 p Q)

private theorem ec48090_3697_1_742 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_429 ec48090_3697_1_427) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_741 p Q (ec48090_3697_1_293 p).1

private theorem ec48090_3697_1_743 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec48090_3697_1_22 p)) ec48090_3697_1_406 → @Eq Real (ec48090_3697_1_195 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec48090_3697_1_22 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_396 ec48090_3697_1_406) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_633 p Q (ec48090_3697_1_195 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec48090_3697_1_22 p)) ec48090_3697_1_396 ec48090_3697_1_406 (ec48090_3697_1_739 p Q)

private theorem ec48090_3697_1_744 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 255)) ec48090_3697_1_512) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_512 Bool.false (nat_lit 255) (ec48090_3697_1_742 p Q)

private theorem ec48090_3697_1_745 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_264 (ec48090_3697_1_595 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_264 (ec48090_3697_1_366 p) (ec48090_3697_1_595 p Q) (ec48090_3697_1_738 p Q)

private theorem ec48090_3697_1_746 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_366 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_264) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_264 (ec48090_3697_1_366 p) (ec48090_3697_1_595 p Q) (ec48090_3697_1_738 p Q)

private theorem ec48090_3697_1_747 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_366 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_264) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_264 (ec48090_3697_1_366 p) (ec48090_3697_1_595 p Q) (ec48090_3697_1_738 p Q)

private theorem ec48090_3697_1_748 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_523 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_515 ec48090_3697_1_523) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_515 ec48090_3697_1_523 Bool.false Bool.false (ec48090_3697_1_744 p Q)

private theorem ec48090_3697_1_749 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_195 p) ec48090_3697_1_395 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_366 p) (ec48090_3697_1_195 p)) (Nat.add ec48090_3697_1_393 ec48090_3697_1_395) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_631 p Q (ec48090_3697_1_366 p) (ec48090_3697_1_195 p) ec48090_3697_1_393 ec48090_3697_1_395 (ec48090_3697_1_747 p Q)

private theorem ec48090_3697_1_750 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_324 p) ec48090_3697_1_30) ec48090_3697_1_502 → @Eq Real (ec48090_3697_1_366 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_324 p) ec48090_3697_1_30) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_392 ec48090_3697_1_502) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_633 p Q (ec48090_3697_1_366 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_324 p) ec48090_3697_1_30) ec48090_3697_1_392 ec48090_3697_1_502 (ec48090_3697_1_746 p Q)

private theorem ec48090_3697_1_751 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_257 (ec48090_3697_1_594 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_257 (ec48090_3697_1_168 p) (ec48090_3697_1_594 p Q) (ec48090_3697_1_745 p Q)

private theorem ec48090_3697_1_752 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_168 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_257) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_257 (ec48090_3697_1_168 p) (ec48090_3697_1_594 p Q) (ec48090_3697_1_745 p Q)

private theorem ec48090_3697_1_753 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_168 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_257) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_257 (ec48090_3697_1_168 p) (ec48090_3697_1_594 p Q) (ec48090_3697_1_745 p Q)

private theorem ec48090_3697_1_754 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec48090_3697_1_168 p))) (Nat.mul (nat_lit 40) ec48090_3697_1_389) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_630 p Q (ec48090_3697_1_168 p) ec48090_3697_1_389 (nat_lit 40) (ec48090_3697_1_753 p Q)

private theorem ec48090_3697_1_755 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_87 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_253) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_253 (ec48090_3697_1_87 p) (ec48090_3697_1_593 p Q) (ec48090_3697_1_751 p Q)

private theorem ec48090_3697_1_756 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_253 (ec48090_3697_1_593 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_253 (ec48090_3697_1_87 p) (ec48090_3697_1_593 p Q) (ec48090_3697_1_751 p Q)

private theorem ec48090_3697_1_757 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_87 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_253) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_253 (ec48090_3697_1_87 p) (ec48090_3697_1_593 p Q) (ec48090_3697_1_751 p Q)

private theorem ec48090_3697_1_758 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_242 p) ec48090_3697_1_363 → @Eq Real (ec48090_3697_1_242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec48090_3697_1_168 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_394 ec48090_3697_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_628 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec48090_3697_1_168 p)) (ec48090_3697_1_242 p) ec48090_3697_1_394 ec48090_3697_1_363 (ec48090_3697_1_754 p Q)

private theorem ec48090_3697_1_759 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_294 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_199 p) (ec48090_3697_1_224 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_430 ec48090_3697_1_518) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_681 p Q (ec48090_3697_1_710 p Q)

private theorem ec48090_3697_1_760 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec48090_3697_1_87 p))) (Nat.mul (nat_lit 500) ec48090_3697_1_386) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_630 p Q (ec48090_3697_1_87 p) ec48090_3697_1_386 (nat_lit 500) (ec48090_3697_1_755 p Q)

private theorem ec48090_3697_1_761 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_196 p) ec48090_3697_1_348 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_87 p) (ec48090_3697_1_196 p)) (Nat.add ec48090_3697_1_387 ec48090_3697_1_348) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_631 p Q (ec48090_3697_1_87 p) (ec48090_3697_1_196 p) ec48090_3697_1_387 ec48090_3697_1_348 (ec48090_3697_1_757 p Q)

private theorem ec48090_3697_1_762 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3697_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_251) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_251 ec48090_3697_1_26 (ec48090_3697_1_591 p Q) (ec48090_3697_1_756 p Q)

private theorem ec48090_3697_1_763 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) ec48090_3697_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_251) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_251 ec48090_3697_1_26 (ec48090_3697_1_591 p Q) (ec48090_3697_1_756 p Q)

private theorem ec48090_3697_1_764 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_251 (ec48090_3697_1_591 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_251 ec48090_3697_1_26 (ec48090_3697_1_591 p Q) (ec48090_3697_1_756 p Q)

private theorem ec48090_3697_1_765 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_322 p) (ec48090_3697_1_297 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_424 ec48090_3697_1_411) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_687 p Q (ec48090_3697_1_704 p Q)

private theorem ec48090_3697_1_766 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_424 ec48090_3697_1_411) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_765 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec48090_3697_1_315 p) (ec48090_3697_1_295 p) (ec48090_3697_1_457 p))

private theorem ec48090_3697_1_767 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_208 p) ec48090_3697_1_379 → @Eq Real (ec48090_3697_1_208 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec48090_3697_1_87 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_388 ec48090_3697_1_379) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_628 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec48090_3697_1_87 p)) (ec48090_3697_1_208 p) ec48090_3697_1_388 ec48090_3697_1_379 (ec48090_3697_1_760 p Q)

private theorem ec48090_3697_1_768 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_66 ec48090_3697_1_29) (Nat.add ec48090_3697_1_421 ec48090_3697_1_420) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_709 p Q (ec48090_3697_1_688 p Q)

private theorem ec48090_3697_1_769 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_55 ec48090_3697_1_29) (Nat.add ec48090_3697_1_423 ec48090_3697_1_420) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_708 p Q (ec48090_3697_1_688 p Q)

private theorem ec48090_3697_1_770 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 255)) ec48090_3697_1_507) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_507 Bool.false (nat_lit 255) (ec48090_3697_1_766 p Q)

private theorem ec48090_3697_1_771 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_247 (ec48090_3697_1_587 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_247 ec48090_3697_1_23 (ec48090_3697_1_587 p Q) (ec48090_3697_1_764 p Q)

private theorem ec48090_3697_1_772 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) ec48090_3697_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_247) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_247 ec48090_3697_1_23 (ec48090_3697_1_587 p Q) (ec48090_3697_1_764 p Q)

private theorem ec48090_3697_1_773 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3697_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_247) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_247 ec48090_3697_1_23 (ec48090_3697_1_587 p Q) (ec48090_3697_1_764 p Q)

private theorem ec48090_3697_1_774 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_475 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_510 ec48090_3697_1_475) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_510 ec48090_3697_1_475 Bool.false Bool.false (ec48090_3697_1_770 p Q)

private theorem ec48090_3697_1_775 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_208 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_244) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_244 (ec48090_3697_1_208 p) (ec48090_3697_1_585 p Q) (ec48090_3697_1_771 p Q)

private theorem ec48090_3697_1_776 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_244 (ec48090_3697_1_585 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_244 (ec48090_3697_1_208 p) (ec48090_3697_1_585 p Q) (ec48090_3697_1_771 p Q)

private theorem ec48090_3697_1_777 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_208 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_244) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_244 (ec48090_3697_1_208 p) (ec48090_3697_1_585 p Q) (ec48090_3697_1_771 p Q)

private theorem ec48090_3697_1_778 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_207 p) ec48090_3697_1_354 → @Eq Real (ec48090_3697_1_207 p) (ec48090_3697_1_208 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_380 ec48090_3697_1_354) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_628 p Q (ec48090_3697_1_208 p) (ec48090_3697_1_207 p) ec48090_3697_1_380 ec48090_3697_1_354 (ec48090_3697_1_777 p Q)

private theorem ec48090_3697_1_779 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) ec48090_3697_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_232) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_232 ec48090_3697_1_24 (ec48090_3697_1_584 p Q) (ec48090_3697_1_776 p Q)

private theorem ec48090_3697_1_780 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_232 (ec48090_3697_1_584 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_232 ec48090_3697_1_24 (ec48090_3697_1_584 p Q) (ec48090_3697_1_776 p Q)

private theorem ec48090_3697_1_781 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3697_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_232) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_232 ec48090_3697_1_24 (ec48090_3697_1_584 p Q) (ec48090_3697_1_776 p Q)

private theorem ec48090_3697_1_782 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_306 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_227) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_227 (ec48090_3697_1_306 p Q) (ec48090_3697_1_579 p Q) (ec48090_3697_1_780 p Q)

private theorem ec48090_3697_1_783 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_227 (ec48090_3697_1_579 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_227 (ec48090_3697_1_306 p Q) (ec48090_3697_1_579 p Q) (ec48090_3697_1_780 p Q)

private theorem ec48090_3697_1_784 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_306 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_227) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_227 (ec48090_3697_1_306 p Q) (ec48090_3697_1_579 p Q) (ec48090_3697_1_780 p Q)

private theorem ec48090_3697_1_785 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec48090_3697_1_70 p) (ec48090_3697_1_87 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_437 ec48090_3697_1_387) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_663 p Q (ec48090_3697_1_757 p Q)

private theorem ec48090_3697_1_786 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_173 p) (ec48090_3697_1_254 Q)) ec48090_3697_1_479 → @Eq Real (ec48090_3697_1_306 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_173 p) (ec48090_3697_1_254 Q)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_374 ec48090_3697_1_479) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_633 p Q (ec48090_3697_1_306 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_173 p) (ec48090_3697_1_254 Q)) ec48090_3697_1_374 ec48090_3697_1_479 (ec48090_3697_1_782 p Q)

private theorem ec48090_3697_1_787 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_221 (ec48090_3697_1_577 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_221 ec48090_3697_1_21 (ec48090_3697_1_577 p Q) (ec48090_3697_1_783 p Q)

private theorem ec48090_3697_1_788 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) ec48090_3697_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_221) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_221 ec48090_3697_1_21 (ec48090_3697_1_577 p Q) (ec48090_3697_1_783 p Q)

private theorem ec48090_3697_1_789 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3697_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_221) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_221 ec48090_3697_1_21 (ec48090_3697_1_577 p Q) (ec48090_3697_1_783 p Q)

private theorem ec48090_3697_1_790 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_437 ec48090_3697_1_387) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_785 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec48090_3697_1_47 p) (ec48090_3697_1_43 p) (ec48090_3697_1_92 p) (ec48090_3697_1_580 p))

private theorem ec48090_3697_1_791 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_3697_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_66 ec48090_3697_1_29) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_441 ec48090_3697_1_508) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_658 p Q (ec48090_3697_1_768 p Q)

private theorem ec48090_3697_1_792 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_441 ec48090_3697_1_508) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_791 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec48090_3697_1_793 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) ec48090_3697_1_131 ec48090_3697_1_351 → @Eq Real ec48090_3697_1_131 ec48090_3697_1_21 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_373 ec48090_3697_1_351) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_628 p Q ec48090_3697_1_21 ec48090_3697_1_131 ec48090_3697_1_373 ec48090_3697_1_351 (ec48090_3697_1_789 p Q)

private theorem ec48090_3697_1_794 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 4991743)) ec48090_3697_1_503) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_503 Bool.false (nat_lit 4991743) (ec48090_3697_1_790 p Q)

private theorem ec48090_3697_1_795 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_403 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_211) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_211 (ec48090_3697_1_403 p) (ec48090_3697_1_568 p Q) (ec48090_3697_1_787 p Q)

private theorem ec48090_3697_1_796 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_403 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_211) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_211 (ec48090_3697_1_403 p) (ec48090_3697_1_568 p Q) (ec48090_3697_1_787 p Q)

private theorem ec48090_3697_1_797 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_211 (ec48090_3697_1_568 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_211 (ec48090_3697_1_403 p) (ec48090_3697_1_568 p Q) (ec48090_3697_1_787 p Q)

private theorem ec48090_3697_1_798 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 255)) ec48090_3697_1_550) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_550 Bool.false (nat_lit 255) (ec48090_3697_1_792 p Q)

private theorem ec48090_3697_1_799 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_324 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_322 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_407 ec48090_3697_1_412) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_719 p Q (ec48090_3697_1_705 p Q)

private theorem ec48090_3697_1_800 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_407 ec48090_3697_1_412) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_799 p Q (ec48090_3697_1_319 p).1

private theorem ec48090_3697_1_801 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_306 p Q) ec48090_3697_1_375 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_403 p) (ec48090_3697_1_306 p Q)) (Nat.add ec48090_3697_1_370 ec48090_3697_1_375) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_631 p Q (ec48090_3697_1_403 p) (ec48090_3697_1_306 p Q) ec48090_3697_1_370 ec48090_3697_1_375 (ec48090_3697_1_795 p Q)

private theorem ec48090_3697_1_802 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_555 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_505 ec48090_3697_1_555) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_505 ec48090_3697_1_555 Bool.false Bool.false (ec48090_3697_1_794 p Q)

private theorem ec48090_3697_1_803 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_366 p) (ec48090_3697_1_195 p)) ec48090_3697_1_491 → @Eq Real (ec48090_3697_1_403 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_366 p) (ec48090_3697_1_195 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_371 ec48090_3697_1_491) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_633 p Q (ec48090_3697_1_403 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_366 p) (ec48090_3697_1_195 p)) ec48090_3697_1_371 ec48090_3697_1_491 (ec48090_3697_1_796 p Q)

private theorem ec48090_3697_1_804 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_200 (ec48090_3697_1_556 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_200 (ec48090_3697_1_462 p Q) (ec48090_3697_1_556 p Q) (ec48090_3697_1_797 p Q)

private theorem ec48090_3697_1_805 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_462 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_200) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_200 (ec48090_3697_1_462 p Q) (ec48090_3697_1_556 p Q) (ec48090_3697_1_797 p Q)

private theorem ec48090_3697_1_806 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_462 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_200) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_200 (ec48090_3697_1_462 p Q) (ec48090_3697_1_556 p Q) (ec48090_3697_1_797 p Q)

private theorem ec48090_3697_1_807 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 255)) ec48090_3697_1_504) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_504 Bool.false (nat_lit 255) (ec48090_3697_1_800 p Q)

private theorem ec48090_3697_1_808 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_489 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_551 ec48090_3697_1_489) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_551 ec48090_3697_1_489 Bool.false Bool.false (ec48090_3697_1_798 p Q)

private theorem ec48090_3697_1_809 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_324 p) ec48090_3697_1_30) (Nat.add ec48090_3697_1_408 ec48090_3697_1_410) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_718 p Q (ec48090_3697_1_711 p Q)

private theorem ec48090_3697_1_810 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_193 (ec48090_3697_1_547 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_193 (ec48090_3697_1_254 Q) (ec48090_3697_1_547 p Q) (ec48090_3697_1_804 p Q)

private theorem ec48090_3697_1_811 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_254 Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_193) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_193 (ec48090_3697_1_254 Q) (ec48090_3697_1_547 p Q) (ec48090_3697_1_804 p Q)

private theorem ec48090_3697_1_812 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_254 Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_193) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_193 (ec48090_3697_1_254 Q) (ec48090_3697_1_547 p Q) (ec48090_3697_1_804 p Q)

private theorem ec48090_3697_1_813 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_403 p) (ec48090_3697_1_306 p Q)) ec48090_3697_1_466 → @Eq Real (ec48090_3697_1_462 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_403 p) (ec48090_3697_1_306 p Q)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_369 ec48090_3697_1_466) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_633 p Q (ec48090_3697_1_462 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_403 p) (ec48090_3697_1_306 p Q)) ec48090_3697_1_369 ec48090_3697_1_466 (ec48090_3697_1_805 p Q)

private theorem ec48090_3697_1_814 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_515 ec48090_3697_1_523) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_748 p Q (ec48090_3697_1_682 p Q)

private theorem ec48090_3697_1_815 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_549 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_506 ec48090_3697_1_549) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_506 ec48090_3697_1_549 Bool.false Bool.false (ec48090_3697_1_807 p Q)

private theorem ec48090_3697_1_816 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_183) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_183 (ec48090_3697_1_242 p) (ec48090_3697_1_530 p Q) (ec48090_3697_1_810 p Q)

private theorem ec48090_3697_1_817 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_183 (ec48090_3697_1_530 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_183 (ec48090_3697_1_242 p) (ec48090_3697_1_530 p Q) (ec48090_3697_1_810 p Q)

private theorem ec48090_3697_1_818 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_183) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_183 (ec48090_3697_1_242 p) (ec48090_3697_1_530 p Q) (ec48090_3697_1_810 p Q)

private theorem ec48090_3697_1_819 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_70 p) ec48090_3697_1_24)) (Nat.add ec48090_3697_1_437 ec48090_3697_1_376) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_662 p Q (ec48090_3697_1_781 p Q)

private theorem ec48090_3697_1_820 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_254 Q)) ec48090_3697_1_365 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_242 p) (ec48090_3697_1_254 Q))) (Nat.add ec48090_3697_1_362 ec48090_3697_1_365) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_629 p Q (ec48090_3697_1_242 p) (ec48090_3697_1_254 Q) ec48090_3697_1_362 ec48090_3697_1_365 (ec48090_3697_1_816 p Q)

private theorem ec48090_3697_1_821 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_243 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_172) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_172 (ec48090_3697_1_243 p) (ec48090_3697_1_513 p Q) (ec48090_3697_1_817 p Q)

private theorem ec48090_3697_1_822 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_172) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_172 (ec48090_3697_1_243 p) (ec48090_3697_1_513 p Q) (ec48090_3697_1_817 p Q)

private theorem ec48090_3697_1_823 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_172 (ec48090_3697_1_513 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_172 (ec48090_3697_1_243 p) (ec48090_3697_1_513 p Q) (ec48090_3697_1_817 p Q)

private theorem ec48090_3697_1_824 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_243 p) ec48090_3697_1_357 → @Eq Real (ec48090_3697_1_243 p) (ec48090_3697_1_95 p ec48090_3697_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_500 ec48090_3697_1_357) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_628 p Q (ec48090_3697_1_95 p ec48090_3697_1_24) (ec48090_3697_1_243 p) ec48090_3697_1_500 ec48090_3697_1_357 (ec48090_3697_1_819 p Q)

private theorem ec48090_3697_1_825 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_22 p) ec48090_3697_1_404 → @LE.le Real Real.instLE (ec48090_3697_1_243 p) (ec48090_3697_1_22 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_358 ec48090_3697_1_404) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_637 p Q (ec48090_3697_1_243 p) (ec48090_3697_1_22 p) ec48090_3697_1_358 ec48090_3697_1_404 (ec48090_3697_1_822 p Q)

private theorem ec48090_3697_1_826 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_165 (ec48090_3697_1_452 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_165 (ec48090_3697_1_339 p Q) (ec48090_3697_1_452 p) (ec48090_3697_1_823 p Q)

private theorem ec48090_3697_1_827 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_339 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_165) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_165 (ec48090_3697_1_339 p Q) (ec48090_3697_1_452 p) (ec48090_3697_1_823 p Q)

private theorem ec48090_3697_1_828 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_339 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_165) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_165 (ec48090_3697_1_339 p Q) (ec48090_3697_1_452 p) (ec48090_3697_1_823 p Q)

private theorem ec48090_3697_1_829 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_153 (ec48090_3697_1_433 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_153 (ec48090_3697_1_207 p) (ec48090_3697_1_433 p) (ec48090_3697_1_826 p Q)

private theorem ec48090_3697_1_830 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_207 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_153) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_153 (ec48090_3697_1_207 p) (ec48090_3697_1_433 p) (ec48090_3697_1_826 p Q)

private theorem ec48090_3697_1_831 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_207 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_153) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_153 (ec48090_3697_1_207 p) (ec48090_3697_1_433 p) (ec48090_3697_1_826 p Q)

private theorem ec48090_3697_1_832 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_462 p Q) ec48090_3697_1_368 → @LT.lt Real Real.instLT (ec48090_3697_1_339 p Q) (ec48090_3697_1_462 p Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_356 ec48090_3697_1_368) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_635 p Q (ec48090_3697_1_339 p Q) (ec48090_3697_1_462 p Q) ec48090_3697_1_356 ec48090_3697_1_368 (ec48090_3697_1_827 p Q)

private theorem ec48090_3697_1_833 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3697_1_131) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_142) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_142 ec48090_3697_1_131 (ec48090_3697_1_397 p) (ec48090_3697_1_829 p Q)

private theorem ec48090_3697_1_834 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_142 (ec48090_3697_1_397 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_142 ec48090_3697_1_131 (ec48090_3697_1_397 p) (ec48090_3697_1_829 p Q)

private theorem ec48090_3697_1_835 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) ec48090_3697_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_142) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_142 ec48090_3697_1_131 (ec48090_3697_1_397 p) (ec48090_3697_1_829 p Q)

private theorem ec48090_3697_1_836 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_84 p) ec48090_3697_1_402 → @LE.le Real Real.instLE (ec48090_3697_1_207 p) (ec48090_3697_1_84 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_353 ec48090_3697_1_402) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_637 p Q (ec48090_3697_1_207 p) (ec48090_3697_1_84 p) ec48090_3697_1_353 ec48090_3697_1_402 (ec48090_3697_1_830 p Q)

private theorem ec48090_3697_1_837 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_84 p) (ec48090_3697_1_22 p))) (Nat.add ec48090_3697_1_401 ec48090_3697_1_405) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_732 p Q (ec48090_3697_1_722 p Q)

private theorem ec48090_3697_1_838 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) ec48090_3697_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_119) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_119 ec48090_3697_1_25 (ec48090_3697_1_377 p) (ec48090_3697_1_834 p Q)

private theorem ec48090_3697_1_839 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3697_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_119) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_119 ec48090_3697_1_25 (ec48090_3697_1_377 p) (ec48090_3697_1_834 p Q)

private theorem ec48090_3697_1_840 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_119 (ec48090_3697_1_377 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_119 ec48090_3697_1_25 (ec48090_3697_1_377 p) (ec48090_3697_1_834 p Q)

private theorem ec48090_3697_1_841 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_70 p) ec48090_3697_1_436 → @LE.le Real Real.instLE ec48090_3697_1_131 (ec48090_3697_1_70 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_352 ec48090_3697_1_436) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_637 p Q ec48090_3697_1_131 (ec48090_3697_1_70 p) ec48090_3697_1_352 ec48090_3697_1_436 (ec48090_3697_1_833 p Q)

private theorem ec48090_3697_1_842 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_168 p) ec48090_3697_1_390 → @Eq Real (ec48090_3697_1_168 p) (ec48090_3697_1_91 p (ec48090_3697_1_22 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_497 ec48090_3697_1_390) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_628 p Q (ec48090_3697_1_91 p (ec48090_3697_1_22 p)) (ec48090_3697_1_168 p) ec48090_3697_1_497 ec48090_3697_1_390 (ec48090_3697_1_837 p Q)

private theorem ec48090_3697_1_843 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_86 (ec48090_3697_1_331 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_86 (ec48090_3697_1_196 p) (ec48090_3697_1_331 p) (ec48090_3697_1_840 p Q)

private theorem ec48090_3697_1_844 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_196 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_86) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_86 (ec48090_3697_1_196 p) (ec48090_3697_1_331 p) (ec48090_3697_1_840 p Q)

private theorem ec48090_3697_1_845 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_196 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_86) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_86 (ec48090_3697_1_196 p) (ec48090_3697_1_331 p) (ec48090_3697_1_840 p Q)

private theorem ec48090_3697_1_846 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_3697_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_3697_1_29) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_428 ec48090_3697_1_383) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_698 p Q (ec48090_3697_1_763 p Q)

private theorem ec48090_3697_1_847 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_428 ec48090_3697_1_383) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_846 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 125) (nat_lit 3) (nat_lit 5) ((by decide +kernel)))

private theorem ec48090_3697_1_848 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) ec48090_3697_1_55 ec48090_3697_1_423 → @Eq Real ec48090_3697_1_25 ec48090_3697_1_55 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_349 ec48090_3697_1_423) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_633 p Q ec48090_3697_1_25 ec48090_3697_1_55 ec48090_3697_1_349 ec48090_3697_1_423 (ec48090_3697_1_839 p Q)

private theorem ec48090_3697_1_849 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_32 ec48090_3697_1_250 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_32 (ec48090_3697_1_245 p) ec48090_3697_1_250 (ec48090_3697_1_843 p Q)

private theorem ec48090_3697_1_850 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48090_3697_1_245 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_32) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_32 (ec48090_3697_1_245 p) ec48090_3697_1_250 (ec48090_3697_1_843 p Q)

private theorem ec48090_3697_1_851 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (ec48090_3697_1_245 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_32) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_32 (ec48090_3697_1_245 p) ec48090_3697_1_250 (ec48090_3697_1_843 p Q)

private theorem ec48090_3697_1_852 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_91 p ec48090_3697_1_25) ec48090_3697_1_471 → @Eq Real (ec48090_3697_1_196 p) (ec48090_3697_1_91 p ec48090_3697_1_25) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_346 ec48090_3697_1_471) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_633 p Q (ec48090_3697_1_196 p) (ec48090_3697_1_91 p ec48090_3697_1_25) ec48090_3697_1_346 ec48090_3697_1_471 (ec48090_3697_1_845 p Q)

private theorem ec48090_3697_1_853 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 8959)) ec48090_3697_1_496) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_496 Bool.false (nat_lit 8959) (ec48090_3697_1_847 p Q)

private theorem ec48090_3697_1_854 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_3697_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_3697_1_29) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_425 ec48090_3697_1_381) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_697 p Q (ec48090_3697_1_772 p Q)

private theorem ec48090_3697_1_855 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_425 ec48090_3697_1_381) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_854 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))

private theorem ec48090_3697_1_856 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_53 ec48090_3697_1_26)) (Nat.add ec48090_3697_1_419 ec48090_3697_1_384) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_707 p Q (ec48090_3697_1_762 p Q)

private theorem ec48090_3697_1_857 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q) ec48090_3697_1_13 ec48090_3697_1_134 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_623 p Q ec48090_3697_1_13 ec48090_3697_1_191 ec48090_3697_1_134 (ec48090_3697_1_849 p Q)

private theorem ec48090_3697_1_858 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) ec48090_3697_1_191 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 ec48090_3697_1_13) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q ec48090_3697_1_13 ec48090_3697_1_191 ec48090_3697_1_134 (ec48090_3697_1_849 p Q)

private theorem ec48090_3697_1_859 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3697_1_191) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 ec48090_3697_1_13) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q ec48090_3697_1_13 ec48090_3697_1_191 ec48090_3697_1_134 (ec48090_3697_1_849 p Q)

private theorem ec48090_3697_1_860 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_87 p) (ec48090_3697_1_196 p)) ec48090_3697_1_463 → @Eq Real (ec48090_3697_1_245 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_87 p) (ec48090_3697_1_196 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_342 ec48090_3697_1_463) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_633 p Q (ec48090_3697_1_245 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_87 p) (ec48090_3697_1_196 p)) ec48090_3697_1_342 ec48090_3697_1_463 (ec48090_3697_1_850 p Q)

private theorem ec48090_3697_1_861 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_490 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_501 ec48090_3697_1_490) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_501 ec48090_3697_1_490 Bool.false Bool.false (ec48090_3697_1_853 p Q)

private theorem ec48090_3697_1_862 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 5000447)) ec48090_3697_1_495) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_495 Bool.false (nat_lit 5000447) (ec48090_3697_1_855 p Q)

private theorem ec48090_3697_1_863 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_195 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec48090_3697_1_22 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_396 ec48090_3697_1_406) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_743 p Q (ec48090_3697_1_725 p Q)

private theorem ec48090_3697_1_864 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_396 ec48090_3697_1_406) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_863 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_3697_1_44 ((by decide +kernel))).2.2.1

private theorem ec48090_3697_1_865 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) ec48090_3697_1_24 ec48090_3697_1_378 → @Eq Real ec48090_3697_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_53 ec48090_3697_1_26) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_493 ec48090_3697_1_378) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_628 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_53 ec48090_3697_1_26) ec48090_3697_1_24 ec48090_3697_1_493 ec48090_3697_1_378 (ec48090_3697_1_856 p Q)

private theorem ec48090_3697_1_866 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48090_3697_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48090_3697_1_329 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_625 p Q (nat_lit 1) ec48090_3697_1_51 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1138184144)) (ec48090_3697_1_857 p Q)

private theorem ec48090_3697_1_867 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1138184144) ec48090_3697_1_329 (ec48090_3697_1_622 p Q)) ec48090_3697_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48090_3697_1_329 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_624 p Q (nat_lit 1) ec48090_3697_1_51 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1138184144)) (ec48090_3697_1_857 p Q)

private theorem ec48090_3697_1_868 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec48090_3697_1_191)) (Nat.mul (nat_lit 594) ec48090_3697_1_337) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_630 p Q ec48090_3697_1_191 ec48090_3697_1_337 (nat_lit 594) (ec48090_3697_1_859 p Q)

private theorem ec48090_3697_1_869 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec48090_3697_1_191) (Nat.mul (nat_lit 1) ec48090_3697_1_336) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_636 p Q ec48090_3697_1_191 ec48090_3697_1_336 (nat_lit 1) (ec48090_3697_1_858 p Q)

private theorem ec48090_3697_1_870 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_60 ec48090_3697_1_23)) (Nat.add ec48090_3697_1_422 ec48090_3697_1_382) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_706 p Q (ec48090_3697_1_773 p Q)

private theorem ec48090_3697_1_871 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) ec48090_3697_1_27 ec48090_3697_1_417 → @Eq Real ec48090_3697_1_27 ec48090_3697_1_191 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_337 ec48090_3697_1_417) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_628 p Q ec48090_3697_1_191 ec48090_3697_1_27 ec48090_3697_1_337 ec48090_3697_1_417 (ec48090_3697_1_859 p Q)

private theorem ec48090_3697_1_872 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 255)) ec48090_3697_1_494) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_494 Bool.false (nat_lit 255) (ec48090_3697_1_864 p Q)

private theorem ec48090_3697_1_873 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) ec48090_3697_1_191 ec48090_3697_1_336 → @Eq Real ec48090_3697_1_191 ec48090_3697_1_51 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_333 ec48090_3697_1_336) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_628 p Q ec48090_3697_1_51 ec48090_3697_1_191 ec48090_3697_1_333 ec48090_3697_1_336 (ec48090_3697_1_866 p Q)

private theorem ec48090_3697_1_874 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48090_3697_1_29) ec48090_3697_1_426 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec48090_3697_1_191) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48090_3697_1_29) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_343 ec48090_3697_1_426) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_637 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec48090_3697_1_191) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48090_3697_1_29) ec48090_3697_1_343 ec48090_3697_1_426 (ec48090_3697_1_868 p Q)

private theorem ec48090_3697_1_875 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) ec48090_3697_1_21 ec48090_3697_1_372 → @Eq Real ec48090_3697_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_60 ec48090_3697_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_492 ec48090_3697_1_372) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_628 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_60 ec48090_3697_1_23) ec48090_3697_1_21 ec48090_3697_1_492 ec48090_3697_1_372 (ec48090_3697_1_870 p Q)

private theorem ec48090_3697_1_876 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_570 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_499 ec48090_3697_1_570) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_499 ec48090_3697_1_570 Bool.false Bool.false (ec48090_3697_1_872 p Q)

private theorem ec48090_3697_1_877 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_3697_1_51 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add (nat_lit 0) ec48090_3697_1_334) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_635 p Q OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_3697_1_51 (nat_lit 0) ec48090_3697_1_334 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48090_3697_1_626 p Q)) (ec48090_3697_1_867 p Q)

private theorem ec48090_3697_1_878 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add (nat_lit 0) ec48090_3697_1_334) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_877 p Q OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec48090_3697_1_879 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_234 p) (ec48090_3697_1_245 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_443 ec48090_3697_1_341) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_650 p Q (ec48090_3697_1_851 p Q)

private theorem ec48090_3697_1_880 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_3697_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_55 ec48090_3697_1_29) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_409 ec48090_3697_1_509) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_714 p Q (ec48090_3697_1_769 p Q)

private theorem ec48090_3697_1_881 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_409 ec48090_3697_1_509) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_880 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 20) (nat_lit 2) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec48090_3697_1_882 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_443 ec48090_3697_1_341) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_879 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec48090_3697_1_226 p) (ec48090_3697_1_241 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec48090_3697_1_43 p) (ec48090_3697_1_171 p) (ec48090_3697_1_190 p) (ec48090_3697_1_226 p) (ec48090_3697_1_241 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec48090_3697_1_151 p (ec48090_3697_1_171 p)) (ec48090_3697_1_226 p) (ec48090_3697_1_261 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec48090_3697_1_43 p) (ec48090_3697_1_171 p) (ec48090_3697_1_176 p) (ec48090_3697_1_228 p) (ec48090_3697_1_261 p) (ec48090_3697_1_62 p) (ec48090_3697_1_174 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec48090_3697_1_43 p) ec48090_3697_1_51 (ec48090_3697_1_228 p) (ec48090_3697_1_228 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec48090_3697_1_228 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec48090_3697_1_171 p) (ec48090_3697_1_43 p) (ec48090_3697_1_228 p) (ec48090_3697_1_176 p) (ec48090_3697_1_261 p) (ec48090_3697_1_174 p) (ec48090_3697_1_62 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec48090_3697_1_43 p) (ec48090_3697_1_228 p) ec48090_3697_1_51 (ec48090_3697_1_228 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec48090_3697_1_228 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec48090_3697_1_241 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec48090_3697_1_44 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))))

private theorem ec48090_3697_1_883 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec48090_3697_1_131 (ec48090_3697_1_70 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_352 ec48090_3697_1_436) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_841 p Q (ec48090_3697_1_659 p Q)

private theorem ec48090_3697_1_884 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 99704825)) ec48090_3697_1_338) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_338 Bool.true (nat_lit 99704825) (ec48090_3697_1_878 p Q)

private theorem ec48090_3697_1_885 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_352 ec48090_3697_1_436) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_883 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec48090_3697_1_101 (ec48090_3697_1_47 p) (ec48090_3697_1_133 p) ec48090_3697_1_578)

private theorem ec48090_3697_1_886 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 255)) ec48090_3697_1_548) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_548 Bool.false (nat_lit 255) (ec48090_3697_1_881 p Q)

private theorem ec48090_3697_1_887 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 255)) ec48090_3697_1_487) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_487 Bool.false (nat_lit 255) (ec48090_3697_1_882 p Q)

private theorem ec48090_3697_1_888 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 5000447)) ec48090_3697_1_488) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_488 Bool.false (nat_lit 5000447) (ec48090_3697_1_885 p Q)

private theorem ec48090_3697_1_889 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_366 p) (ec48090_3697_1_195 p)) (Nat.add ec48090_3697_1_393 ec48090_3697_1_395) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_749 p Q (ec48090_3697_1_740 p Q)

private theorem ec48090_3697_1_890 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_505 ec48090_3697_1_555) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_802 p Q (ec48090_3697_1_730 p Q)

private theorem ec48090_3697_1_891 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_3697_1_25 ec48090_3697_1_55 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_349 ec48090_3697_1_423) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_848 p Q (ec48090_3697_1_701 p Q)

private theorem ec48090_3697_1_892 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_349 ec48090_3697_1_423) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_891 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel)))

private theorem ec48090_3697_1_893 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_581 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_572 ec48090_3697_1_581) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_572 ec48090_3697_1_581 Bool.false Bool.false (ec48090_3697_1_890 p Q)

private theorem ec48090_3697_1_894 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 255)) ec48090_3697_1_481) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_481 Bool.false (nat_lit 255) (ec48090_3697_1_892 p Q)

private theorem ec48090_3697_1_895 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec48090_3697_1_243 p) (ec48090_3697_1_22 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_358 ec48090_3697_1_404) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_825 p Q (ec48090_3697_1_721 p Q)

private theorem ec48090_3697_1_896 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_208 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec48090_3697_1_87 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_388 ec48090_3697_1_379) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_767 p Q (ec48090_3697_1_775 p Q)

private theorem ec48090_3697_1_897 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_388 ec48090_3697_1_379) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_896 p Q (ec48090_3697_1_167 p).2.1

private theorem ec48090_3697_1_898 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_358 ec48090_3697_1_404) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_895 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec48090_3697_1_239 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec48090_3697_1_19 p) (ec48090_3697_1_614 p))

private theorem ec48090_3697_1_899 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_3697_1_27 ec48090_3697_1_191 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_337 ec48090_3697_1_417) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_871 p Q (ec48090_3697_1_696 p Q)

private theorem ec48090_3697_1_900 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_337 ec48090_3697_1_417) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_899 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec48090_3697_1_901 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_173 p) (ec48090_3697_1_254 Q)) (Nat.add ec48090_3697_1_399 ec48090_3697_1_364) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_736 p Q (ec48090_3697_1_811 p Q)

private theorem ec48090_3697_1_902 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 9983)) ec48090_3697_1_485) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_485 Bool.false (nat_lit 9983) (ec48090_3697_1_897 p Q)

private theorem ec48090_3697_1_903 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_563 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_484 ec48090_3697_1_563) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_484 ec48090_3697_1_563 Bool.false Bool.false (ec48090_3697_1_894 p Q)

private theorem ec48090_3697_1_904 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec48090_3697_1_191) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48090_3697_1_29) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_343 ec48090_3697_1_426) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_874 p Q (ec48090_3697_1_691 p Q)

private theorem ec48090_3697_1_905 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_343 ec48090_3697_1_426) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_904 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec48090_3697_1_906 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 8959)) ec48090_3697_1_478) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_478 Bool.false (nat_lit 8959) (ec48090_3697_1_898 p Q)

private theorem ec48090_3697_1_907 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 30028287)) ec48090_3697_1_473) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_473 Bool.false (nat_lit 30028287) (ec48090_3697_1_900 p Q)

private theorem ec48090_3697_1_908 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 117300)) ec48090_3697_1_480) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_480 Bool.false (nat_lit 117300) (ec48090_3697_1_905 p Q)

private theorem ec48090_3697_1_909 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_476 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_486 ec48090_3697_1_476) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_486 ec48090_3697_1_476 Bool.false Bool.false (ec48090_3697_1_902 p Q)

private theorem ec48090_3697_1_910 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_344 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_482 ec48090_3697_1_344) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_482 ec48090_3697_1_344 Bool.false Bool.true (ec48090_3697_1_906 p Q)

private theorem ec48090_3697_1_911 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_564 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_483 ec48090_3697_1_564) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_483 ec48090_3697_1_564 Bool.false Bool.false (ec48090_3697_1_908 p Q)

private theorem ec48090_3697_1_912 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_366 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_324 p) ec48090_3697_1_30) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_392 ec48090_3697_1_502) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_750 p Q (ec48090_3697_1_809 p Q)

private theorem ec48090_3697_1_913 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec48090_3697_1_207 p) (ec48090_3697_1_84 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_353 ec48090_3697_1_402) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_836 p Q (ec48090_3697_1_729 p Q)

private theorem ec48090_3697_1_914 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_353 ec48090_3697_1_402) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_913 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec48090_3697_1_198 p) (ec48090_3697_1_41 p) (ec48090_3697_1_218 p) (ec48090_3697_1_586 p))

private theorem ec48090_3697_1_915 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 9983)) ec48090_3697_1_474) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_474 Bool.false (nat_lit 9983) (ec48090_3697_1_914 p Q)

private theorem ec48090_3697_1_916 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_84 p) ec48090_3697_1_25) (Nat.add ec48090_3697_1_402 ec48090_3697_1_350) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_731 p Q (ec48090_3697_1_838 p Q)

private theorem ec48090_3697_1_917 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec48090_3697_1_168 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_394 ec48090_3697_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_758 p Q (ec48090_3697_1_818 p Q)

private theorem ec48090_3697_1_918 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_394 ec48090_3697_1_363) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_917 p Q (ec48090_3697_1_209 p).2.1

private theorem ec48090_3697_1_919 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_22 p) ec48090_3697_1_201) (Nat.add ec48090_3697_1_404 ec48090_3697_1_340) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_726 p Q (ec48090_3697_1_869 p Q)

private theorem ec48090_3697_1_920 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 255)) ec48090_3697_1_472) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_472 Bool.false (nat_lit 255) (ec48090_3697_1_918 p Q)

private theorem ec48090_3697_1_921 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_403 p) (ec48090_3697_1_306 p Q)) (Nat.add ec48090_3697_1_370 ec48090_3697_1_375) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_801 p Q (ec48090_3697_1_784 p Q)

private theorem ec48090_3697_1_922 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_168 p) (ec48090_3697_1_91 p (ec48090_3697_1_22 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_497 ec48090_3697_1_390) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_842 p Q (ec48090_3697_1_752 p Q)

private theorem ec48090_3697_1_923 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_497 ec48090_3697_1_390) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_922 p Q ((ec48090_3697_1_122 p).2.2.2.2.2.2.2.2.2.2.1 (ec48090_3697_1_642 p))

private theorem ec48090_3697_1_924 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 10239)) ec48090_3697_1_543) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_543 Bool.false (nat_lit 10239) (ec48090_3697_1_923 p Q)

private theorem ec48090_3697_1_925 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_87 p) (ec48090_3697_1_196 p)) (Nat.add ec48090_3697_1_387 ec48090_3697_1_348) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_761 p Q (ec48090_3697_1_844 p Q)

private theorem ec48090_3697_1_926 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_546 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_544 ec48090_3697_1_546) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_544 ec48090_3697_1_546 Bool.false Bool.false (ec48090_3697_1_924 p Q)

private theorem ec48090_3697_1_927 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_207 p) (ec48090_3697_1_208 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_380 ec48090_3697_1_354) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_778 p Q (ec48090_3697_1_831 p Q)

private theorem ec48090_3697_1_928 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_380 ec48090_3697_1_354) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_927 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec48090_3697_1_198 p) (ec48090_3697_1_197 p) (ec48090_3697_1_102 p))

private theorem ec48090_3697_1_929 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 9983)) ec48090_3697_1_464) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_464 Bool.false (nat_lit 9983) (ec48090_3697_1_928 p Q)

private theorem ec48090_3697_1_930 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_242 p) (ec48090_3697_1_254 Q))) (Nat.add ec48090_3697_1_362 ec48090_3697_1_365) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_820 p Q (ec48090_3697_1_812 p Q)

private theorem ec48090_3697_1_931 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_3697_1_131 ec48090_3697_1_21 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_373 ec48090_3697_1_351) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_793 p Q (ec48090_3697_1_835 p Q)

private theorem ec48090_3697_1_932 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_373 ec48090_3697_1_351) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_931 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec48090_3697_1_101 Bool.false (nat_lit 1000000) (nat_lit 1) ec48090_3697_1_57)

private theorem ec48090_3697_1_933 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec48090_3697_1_339 p Q) (ec48090_3697_1_462 p Q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_356 ec48090_3697_1_368) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_832 p Q (ec48090_3697_1_806 p Q)

private theorem ec48090_3697_1_934 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48090_3697_1_626 p Q) (ec48090_3697_1_339 p Q) ec48090_3697_1_355 → @Eq Real (ec48090_3697_1_339 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_242 p) (ec48090_3697_1_254 Q)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_458 ec48090_3697_1_355) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_628 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_242 p) (ec48090_3697_1_254 Q)) (ec48090_3697_1_339 p Q) ec48090_3697_1_458 ec48090_3697_1_355 (ec48090_3697_1_930 p Q)

private theorem ec48090_3697_1_935 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 5000447)) ec48090_3697_1_456) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_456 Bool.false (nat_lit 5000447) (ec48090_3697_1_932 p Q)

private theorem ec48090_3697_1_936 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_3697_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_53 ec48090_3697_1_26) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_493 ec48090_3697_1_378) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_865 p Q (ec48090_3697_1_779 p Q)

private theorem ec48090_3697_1_937 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_493 ec48090_3697_1_378) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_936 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec48090_3697_1_938 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_243 p) (ec48090_3697_1_95 p ec48090_3697_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_500 ec48090_3697_1_357) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_824 p Q (ec48090_3697_1_821 p Q)

private theorem ec48090_3697_1_939 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_538 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_461 ec48090_3697_1_538) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_461 ec48090_3697_1_538 Bool.false Bool.false (ec48090_3697_1_935 p Q)

private theorem ec48090_3697_1_940 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 8959)) ec48090_3697_1_539) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_539 Bool.false (nat_lit 8959) (ec48090_3697_1_937 p Q)

private theorem ec48090_3697_1_941 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_500 ec48090_3697_1_357) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_938 p Q ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec48090_3697_1_239 p) (ec48090_3697_1_47 p) Bool.false (nat_lit 1000) (nat_lit 1) (ec48090_3697_1_229 p) ((by decide +kernel))).1 (ec48090_3697_1_580 p))

private theorem ec48090_3697_1_942 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 8959)) ec48090_3697_1_535) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_535 Bool.false (nat_lit 8959) (ec48090_3697_1_941 p Q)

private theorem ec48090_3697_1_943 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_498 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_541 ec48090_3697_1_498) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_541 ec48090_3697_1_498 Bool.false Bool.false (ec48090_3697_1_940 p Q)

private theorem ec48090_3697_1_944 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_561 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_536 ec48090_3697_1_561) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_536 ec48090_3697_1_561 Bool.false Bool.false (ec48090_3697_1_942 p Q)

private theorem ec48090_3697_1_945 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_3697_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48090_3697_1_60 ec48090_3697_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_492 ec48090_3697_1_372) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_875 p Q (ec48090_3697_1_788 p Q)

private theorem ec48090_3697_1_946 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_492 ec48090_3697_1_372) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_945 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec48090_3697_1_947 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 5000447)) ec48090_3697_1_537) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_537 Bool.false (nat_lit 5000447) (ec48090_3697_1_946 p Q)

private theorem ec48090_3697_1_948 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_551 ec48090_3697_1_489) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_808 p Q (ec48090_3697_1_887 p Q)

private theorem ec48090_3697_1_949 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_403 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_366 p) (ec48090_3697_1_195 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_371 ec48090_3697_1_491) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_803 p Q (ec48090_3697_1_889 p Q)

private theorem ec48090_3697_1_950 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_506 ec48090_3697_1_549) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_815 p Q (ec48090_3697_1_886 p Q)

private theorem ec48090_3697_1_951 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_575 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_567 ec48090_3697_1_575) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_567 ec48090_3697_1_575 Bool.false Bool.false (ec48090_3697_1_948 p Q)

private theorem ec48090_3697_1_952 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec48090_3697_1_173 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_22 p) ec48090_3697_1_201) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_398 ec48090_3697_1_468) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_737 p Q (ec48090_3697_1_919 p Q)

private theorem ec48090_3697_1_953 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec48090_3697_1_191 ec48090_3697_1_51 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_333 ec48090_3697_1_336) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_873 p Q (ec48090_3697_1_858 p Q)

private theorem ec48090_3697_1_954 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_333 ec48090_3697_1_336) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_953 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec48090_3697_1_191 ec48090_3697_1_51 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec48090_3697_1_955 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_510 ec48090_3697_1_475) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_774 p Q (ec48090_3697_1_907 p Q)

private theorem ec48090_3697_1_956 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 99704825)) ec48090_3697_1_445) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_445 Bool.false (nat_lit 99704825) (ec48090_3697_1_954 p Q)

private theorem ec48090_3697_1_957 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_398 ec48090_3697_1_468) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_952 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec48090_3697_1_164 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec48090_3697_1_643 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec48090_3697_1_85 (ec48090_3697_1_255 p) (Nat.add ec48090_3697_1_248 ec48090_3697_1_217) (ec48090_3697_1_164 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (ec48090_3697_1_93 (nat_lit 1)) (Nat.mul (nat_lit 2) ec48090_3697_1_161) (ec48090_3697_1_269 p (nat_lit 1) (ec48090_3697_1_164 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec48090_3697_1_470 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48090_3697_1_273 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_3697_1_161 (nat_lit 2) (ec48090_3697_1_276 p ec48090_3697_1_31 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec48090_3697_1_236 p) (ec48090_3697_1_279 p))) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48090_3697_1_273 p) ec48090_3697_1_248 ec48090_3697_1_217 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48090_3697_1_273 p) (ec48090_3697_1_164 p) (ec48090_3697_1_106 p) ec48090_3697_1_112 ec48090_3697_1_215 (ec48090_3697_1_276 p (nat_lit 1) (ec48090_3697_1_164 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec48090_3697_1_470 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48090_3697_1_273 p) ec48090_3697_1_51 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_3697_1_144 ec48090_3697_1_158 (ec48090_3697_1_269 p ec48090_3697_1_3 ec48090_3697_1_51 (ec48090_3697_1_188 p) (ec48090_3697_1_413 p)) (ec48090_3697_1_414 p)) (ec48090_3697_1_117 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48090_3697_1_273 p) ec48090_3697_1_51 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_3697_1_136 ec48090_3697_1_158 (ec48090_3697_1_276 p ec48090_3697_1_3 ec48090_3697_1_51 (ec48090_3697_1_188 p) (ec48090_3697_1_413 p)) (ec48090_3697_1_414 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4000000004) ec48090_3697_1_33 (ec48090_3697_1_175 p) (Nat.add ec48090_3697_1_182 ec48090_3697_1_152) ec48090_3697_1_51 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_3697_1_81 (ec48090_3697_1_54 ec48090_3697_1_10) (ec48090_3697_1_367 p) (ec48090_3697_1_210 p ec48090_3697_1_10 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_3697_1_143 (ec48090_3697_1_213 p)) (nat_lit 0) ((by decide +kernel)) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48090_3697_1_212 p) ec48090_3697_1_182 ec48090_3697_1_152 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48090_3697_1_212 p) ec48090_3697_1_94 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_3697_1_113 ec48090_3697_1_121 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48090_3697_1_212 p) ec48090_3697_1_51 ec48090_3697_1_77 (nat_lit 1000000000) (ec48090_3697_1_210 p (nat_lit 1) ec48090_3697_1_51 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000004)) (ec48090_3697_1_307 p))) (ec48090_3697_1_214 p ec48090_3697_1_10 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_3697_1_143 (ec48090_3697_1_213 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec48090_3697_1_94 (ec48090_3697_1_239 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4000004004) ec48090_3697_1_76 (ec48090_3697_1_298 p) (Nat.add ec48090_3697_1_219 ec48090_3697_1_223) ec48090_3697_1_94 (ec48090_3697_1_239 p) (Nat.mul (nat_lit 1000000000) ec48090_3697_1_126) (ec48090_3697_1_90 ec48090_3697_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48090_3697_1_313 p) ec48090_3697_1_51 ec48090_3697_1_126 (nat_lit 1000000000) (ec48090_3697_1_310 p (nat_lit 1) ec48090_3697_1_51 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)) (ec48090_3697_1_511 p))) (ec48090_3697_1_314 p ec48090_3697_1_36 (ec48090_3697_1_239 p) (ec48090_3697_1_194 p) (ec48090_3697_1_311 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48090_3697_1_313 p) ec48090_3697_1_219 ec48090_3697_1_223 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48090_3697_1_313 p) ec48090_3697_1_202 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48090_3697_1_313 p) ec48090_3697_1_99 (ec48090_3697_1_47 p) ec48090_3697_1_146 ec48090_3697_1_137 (ec48090_3697_1_317 p ec48090_3697_1_51 ec48090_3697_1_118 (nat_lit 1000000) (ec48090_3697_1_314 p (nat_lit 1) ec48090_3697_1_51 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004)) (ec48090_3697_1_511 p))) (ec48090_3697_1_310 p ec48090_3697_1_8 (ec48090_3697_1_47 p) ec48090_3697_1_139 (ec48090_3697_1_453 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec48090_3697_1_99 ec48090_3697_1_101 (ec48090_3697_1_47 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec48090_3697_1_101 ec48090_3697_1_99 ec48090_3697_1_206) (ec48090_3697_1_133 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48090_3697_1_313 p) (ec48090_3697_1_78 p) (ec48090_3697_1_239 p) ec48090_3697_1_156 ec48090_3697_1_154 (ec48090_3697_1_317 p (ec48090_3697_1_47 p) ec48090_3697_1_140 (nat_lit 1000) (ec48090_3697_1_314 p ec48090_3697_1_8 (ec48090_3697_1_47 p) ec48090_3697_1_139 (ec48090_3697_1_453 p))) (ec48090_3697_1_310 p ec48090_3697_1_36 (ec48090_3697_1_239 p) (ec48090_3697_1_194 p) (ec48090_3697_1_311 p)) (ec48090_3697_1_318 p)))) (ec48090_3697_1_19 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48090_3697_1_212 p) ec48090_3697_1_115 Bool.true (nat_lit 999999998) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48090_3697_1_212 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48090_3697_1_51 (nat_lit 0) ec48090_3697_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48090_3697_1_212 p)) (ec48090_3697_1_367 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))

private theorem ec48090_3697_1_958 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_576 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_560 ec48090_3697_1_576) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_560 ec48090_3697_1_576 Bool.false Bool.false (ec48090_3697_1_955 p Q)

private theorem ec48090_3697_1_959 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_465 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_446 ec48090_3697_1_465) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_446 ec48090_3697_1_465 Bool.false Bool.false (ec48090_3697_1_956 p Q)

private theorem ec48090_3697_1_960 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 255)) ec48090_3697_1_531) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_531 Bool.false (nat_lit 255) (ec48090_3697_1_957 p Q)

private theorem ec48090_3697_1_961 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_306 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_173 p) (ec48090_3697_1_254 Q)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_374 ec48090_3697_1_479) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_786 p Q (ec48090_3697_1_901 p Q)

private theorem ec48090_3697_1_962 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_501 ec48090_3697_1_490) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_861 p Q (ec48090_3697_1_888 p Q)

private theorem ec48090_3697_1_963 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_374 ec48090_3697_1_479) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q) ↦ ec48090_3697_1_961 p Q ((ec48090_3697_1_299 p Q).2.2.2.2.2.2.2.2.2.2.1 (ec48090_3697_1_645 p c Q h))

private theorem ec48090_3697_1_964 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 255)) ec48090_3697_1_528) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_528 Bool.false (nat_lit 255) (ec48090_3697_1_963 p c Q h)

private theorem ec48090_3697_1_965 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_534 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_529 ec48090_3697_1_534) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_529 ec48090_3697_1_534 Bool.false Bool.false (ec48090_3697_1_964 p c Q h)

private theorem ec48090_3697_1_966 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_483 ec48090_3697_1_564) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_911 p Q (ec48090_3697_1_814 p Q)

private theorem ec48090_3697_1_967 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_462 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_403 p) (ec48090_3697_1_306 p Q)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_369 ec48090_3697_1_466) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_813 p Q (ec48090_3697_1_921 p Q)

private theorem ec48090_3697_1_968 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_196 p) (ec48090_3697_1_91 p ec48090_3697_1_25) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_346 ec48090_3697_1_471) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_852 p Q (ec48090_3697_1_916 p Q)

private theorem ec48090_3697_1_969 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_346 ec48090_3697_1_471) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_968 p Q ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec48090_3697_1_190 p) (ec48090_3697_1_41 p) Bool.false (nat_lit 4) (nat_lit 1) (ec48090_3697_1_203 p) ((by decide +kernel))).1 (ec48090_3697_1_588 p))

private theorem ec48090_3697_1_970 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 255)) ec48090_3697_1_522) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_522 Bool.false (nat_lit 255) (ec48090_3697_1_969 p Q)

private theorem ec48090_3697_1_971 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_482 ec48090_3697_1_344) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_910 p Q (ec48090_3697_1_884 p Q)

private theorem ec48090_3697_1_972 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_573 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_524 ec48090_3697_1_573) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_524 ec48090_3697_1_573 Bool.false Bool.false (ec48090_3697_1_970 p Q)

private theorem ec48090_3697_1_973 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_542 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_526 ec48090_3697_1_542) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_526 ec48090_3697_1_542 Bool.true Bool.false (ec48090_3697_1_971 p Q)

private theorem ec48090_3697_1_974 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_245 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_87 p) (ec48090_3697_1_196 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_342 ec48090_3697_1_463) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_860 p Q (ec48090_3697_1_925 p Q)

private theorem ec48090_3697_1_975 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec48090_3697_1_339 p Q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48090_3697_1_242 p) (ec48090_3697_1_254 Q)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_458 ec48090_3697_1_355) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_934 p Q (ec48090_3697_1_828 p Q)

private theorem ec48090_3697_1_976 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_342 ec48090_3697_1_463) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_974 p Q ((ec48090_3697_1_222 p).2.2.2.2.2.2.2.2.2.2.1 ((ec48090_3697_1_222 p).1 (ec48090_3697_1_582 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec48090_3697_1_45 (ec48090_3697_1_249 p) (Nat.add ec48090_3697_1_147 ec48090_3697_1_180) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_190 p) (nat_lit 0) (ec48090_3697_1_56 ec48090_3697_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48090_3697_1_259 p)) (ec48090_3697_1_260 p ec48090_3697_1_6 (ec48090_3697_1_190 p) (ec48090_3697_1_132 p) (ec48090_3697_1_262 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48090_3697_1_259 p) ec48090_3697_1_147 ec48090_3697_1_180 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48090_3697_1_259 p) ec48090_3697_1_108 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48090_3697_1_259 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_41 p) (nat_lit 0) ec48090_3697_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48090_3697_1_259 p)) (ec48090_3697_1_263 p (nat_lit 1) (ec48090_3697_1_41 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec48090_3697_1_385 p)) (ec48090_3697_1_588 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48090_3697_1_259 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec48090_3697_1_41 p)) (ec48090_3697_1_190 p) ec48090_3697_1_125 ec48090_3697_1_129 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48090_3697_1_259 p) (ec48090_3697_1_41 p) ec48090_3697_1_67 (nat_lit 4) (ec48090_3697_1_260 p (nat_lit 1) (ec48090_3697_1_41 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec48090_3697_1_385 p))) (ec48090_3697_1_263 p ec48090_3697_1_6 (ec48090_3697_1_190 p) (ec48090_3697_1_132 p) (ec48090_3697_1_262 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec48090_3697_1_190 p) (ec48090_3697_1_41 p) Bool.false (nat_lit 4) (nat_lit 0) (ec48090_3697_1_203 p)))))))

private theorem ec48090_3697_1_977 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_458 ec48090_3697_1_355) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q) ↦ ec48090_3697_1_975 p Q ((ec48090_3697_1_328 p Q).2.2.2.2.2.2.1 (ec48090_3697_1_644 p c Q h))

private theorem ec48090_3697_1_978 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 255)) ec48090_3697_1_514) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_514 Bool.false (nat_lit 255) (ec48090_3697_1_976 p Q)

private theorem ec48090_3697_1_979 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ (nat_lit 255)) ec48090_3697_1_517) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q) ↦ ec48090_3697_1_632 p Q ec48090_3697_1_517 Bool.false (nat_lit 255) (ec48090_3697_1_977 p c Q h)

private theorem ec48090_3697_1_980 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_460 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_516 ec48090_3697_1_460) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_516 ec48090_3697_1_460 Bool.false Bool.true (ec48090_3697_1_978 p Q)

private theorem ec48090_3697_1_981 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_574 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_519 ec48090_3697_1_574) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_519 ec48090_3697_1_574 Bool.false Bool.false (ec48090_3697_1_979 p c Q h)

private theorem ec48090_3697_1_982 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_541 ec48090_3697_1_498) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_943 p Q (ec48090_3697_1_862 p Q)

private theorem ec48090_3697_1_983 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_559 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_566 ec48090_3697_1_559) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_566 ec48090_3697_1_559 Bool.false Bool.false (ec48090_3697_1_982 p Q)

private theorem ec48090_3697_1_984 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_486 ec48090_3697_1_476) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_909 p Q (ec48090_3697_1_920 p Q)

private theorem ec48090_3697_1_985 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_583 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_557 ec48090_3697_1_583) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_557 ec48090_3697_1_583 Bool.false Bool.false (ec48090_3697_1_984 p Q)

private theorem ec48090_3697_1_986 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_499 ec48090_3697_1_570) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_876 p Q (ec48090_3697_1_950 p Q)

private theorem ec48090_3697_1_987 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_461 ec48090_3697_1_538) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_939 p Q (ec48090_3697_1_947 p Q)

private theorem ec48090_3697_1_988 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_446 ec48090_3697_1_465) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_959 p Q (ec48090_3697_1_929 p Q)

private theorem ec48090_3697_1_989 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_560 ec48090_3697_1_576) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_958 p Q (ec48090_3697_1_966 p Q)

private theorem ec48090_3697_1_990 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_600 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_596 ec48090_3697_1_600) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_596 ec48090_3697_1_600 Bool.false Bool.false (ec48090_3697_1_989 p Q)

private theorem ec48090_3697_1_991 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_566 ec48090_3697_1_559) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_983 p Q (ec48090_3697_1_962 p Q)

private theorem ec48090_3697_1_992 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_484 ec48090_3697_1_563) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_903 p Q (ec48090_3697_1_987 p Q)

private theorem ec48090_3697_1_993 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_604 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_592 ec48090_3697_1_604) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_592 ec48090_3697_1_604 Bool.false Bool.false (ec48090_3697_1_991 p Q)

private theorem ec48090_3697_1_994 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_557 ec48090_3697_1_583) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_985 p Q (ec48090_3697_1_986 p Q)

private theorem ec48090_3697_1_995 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_526 ec48090_3697_1_542) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_973 p Q (ec48090_3697_1_988 p Q)

private theorem ec48090_3697_1_996 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_598 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_569 ec48090_3697_1_598) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_569 ec48090_3697_1_598 Bool.true Bool.false (ec48090_3697_1_995 p Q)

private theorem ec48090_3697_1_997 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_567 ec48090_3697_1_575) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_951 p Q (ec48090_3697_1_992 p Q)

private theorem ec48090_3697_1_998 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_596 ec48090_3697_1_600) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_990 p Q (ec48090_3697_1_997 p Q)

private theorem ec48090_3697_1_999 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_569 ec48090_3697_1_598) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_996 p Q (ec48090_3697_1_994 p Q)

private theorem ec48090_3697_1_1000 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_621 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_611 ec48090_3697_1_621) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q ec48090_3697_1_611 ec48090_3697_1_621 Bool.true Bool.false (ec48090_3697_1_999 p Q)

private theorem ec48090_3697_1_1001 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_611 ec48090_3697_1_621) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_1000 p Q (ec48090_3697_1_998 p Q)

private theorem ec48090_3697_1_1002 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) ec48090_3697_1_647 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add ec48090_3697_1_646 ec48090_3697_1_647) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_654 p Q (ec48090_3697_1_1001 p Q)

private theorem ec48090_3697_1_1004 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_632 p Q

private theorem ec48090_3697_1_1005 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (ec48090_3697_1_400 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_304 p Q) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_400 p) (ec48090_3697_1_304 p Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48090_3697_1_400 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48090_3697_1_304 p Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_400 p) (ec48090_3697_1_304 p Q))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_400 p) → @LE.le Real Real.instLE (ec48090_3697_1_400 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_400 p) (ec48090_3697_1_304 p Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48090_3697_1_304 p Q) → @LE.le Real Real.instLE (ec48090_3697_1_304 p Q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_400 p) (ec48090_3697_1_304 p Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_400 p) (ec48090_3697_1_304 p Q)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_400 p) (ec48090_3697_1_304 p Q))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_400 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_304 p Q)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_400 p) (ec48090_3697_1_304 p Q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48090_3697_1_400 p) (ec48090_3697_1_304 p Q))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_400 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48090_3697_1_304 p Q)))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_455 p Q

private theorem ec48090_3697_1_1006 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48090_3697_1_626 p Q) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec48090_3697_1_634 p Q

private theorem ec48090_3697_1_1009 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec48090_3697_1_459 p Q) (ec48090_3697_1_335 p Q)) → @LT.lt Real Real.instLT (ec48090_3697_1_1008 p Q) (ec48090_3697_1_1007 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec48090_3697_1_459 p Q) (ec48090_3697_1_335 p Q))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec48090_3697_1_1007 p Q) (ec48090_3697_1_1008 p Q) h

private theorem ec48090_3697_1_1010 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q → Not (@LE.le Real Real.instLE (ec48090_3697_1_459 p Q) (ec48090_3697_1_335 p Q)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_1007 p Q) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q) (h_1 : Not (@LE.le Real Real.instLE (ec48090_3697_1_459 p Q) (ec48090_3697_1_335 p Q))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_1008 p Q) (ec48090_3697_1_1007 p Q) ((ec48090_3697_1_328 p Q).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec48090_3697_1_162 p) ec48090_3697_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 20))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_252 Q) (ec48090_3697_1_540 p c Q h))) (ec48090_3697_1_1009 p Q h_1)

private theorem ec48090_3697_1_1011 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q → Not (@LE.le Real Real.instLE (ec48090_3697_1_459 p Q) (ec48090_3697_1_335 p Q)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_400 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q) (h_1 : Not (@LE.le Real Real.instLE (ec48090_3697_1_459 p Q) (ec48090_3697_1_335 p Q))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48090_3697_1_400 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48090_3697_1_400 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec48090_3697_1_1007 p Q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48090_3697_1_400 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_1003 p Q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48090_3697_1_1007 p Q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec48090_3697_1_1005 p Q).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_1003 p Q) (ec48090_3697_1_645 p c Q h))) (ec48090_3697_1_1010 p c Q h h_1))

private theorem ec48090_3697_1_1012 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q → Not (@LE.le Real Real.instLE (ec48090_3697_1_459 p Q) (ec48090_3697_1_335 p Q)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_320 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q) (h_1 : Not (@LE.le Real Real.instLE (ec48090_3697_1_459 p Q) (ec48090_3697_1_335 p Q))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 84) ec48090_3697_1_46 (ec48090_3697_1_447 p) (Nat.add ec48090_3697_1_145 ec48090_3697_1_186) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_320 p) (nat_lit 0) (ec48090_3697_1_64 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48090_3697_1_449 p)) (ec48090_3697_1_448 p (nat_lit 1) (ec48090_3697_1_320 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec48090_3697_1_562 p)) (nat_lit 19) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48090_3697_1_449 p) ec48090_3697_1_145 ec48090_3697_1_186 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48090_3697_1_449 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_361 p) (nat_lit 0) ec48090_3697_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48090_3697_1_449 p)) (ec48090_3697_1_450 p ec48090_3697_1_18 (ec48090_3697_1_361 p) (ec48090_3697_1_327 p) (ec48090_3697_1_451 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48090_3697_1_361 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48090_3697_1_361 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec48090_3697_1_400 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48090_3697_1_361 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_178 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48090_3697_1_400 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec48090_3697_1_391 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec48090_3697_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1) (ec48090_3697_1_1011 p c Q h h_1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48090_3697_1_449 p) (ec48090_3697_1_361 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec48090_3697_1_320 p)) ec48090_3697_1_124 ec48090_3697_1_109 (ec48090_3697_1_448 p ec48090_3697_1_18 (ec48090_3697_1_361 p) (ec48090_3697_1_327 p) (ec48090_3697_1_451 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48090_3697_1_449 p) (ec48090_3697_1_320 p) ec48090_3697_1_80 (nat_lit 20) (ec48090_3697_1_450 p (nat_lit 1) (ec48090_3697_1_320 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec48090_3697_1_562 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec48090_3697_1_361 p) (ec48090_3697_1_320 p) Bool.false (nat_lit 20) (nat_lit 0) (ec48090_3697_1_360 p))))

private theorem ec48090_3697_1_1013_q846_oai :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q → Not (@LE.le Real Real.instLE (ec48090_3697_1_459 p Q) (ec48090_3697_1_335 p Q)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (Q : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.interior (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Ix p c) Q) (h_1 : Not (@LE.le Real Real.instLE (ec48090_3697_1_459 p Q) (ec48090_3697_1_335 p Q))) ↦ ec48090_3697_1_652 p Q (ec48090_3697_1_1002 p Q (ec48090_3697_1_1006 p Q ec48090_3697_1_620 ec48090_3697_1_641 Bool.false Bool.true (ec48090_3697_1_993 p Q (ec48090_3697_1_893 p Q (ec48090_3697_1_944 p Q (ec48090_3697_1_1006 p Q ec48090_3697_1_527 ec48090_3697_1_477 Bool.false Bool.false (ec48090_3697_1_1004 p Q ec48090_3697_1_525 Bool.false (nat_lit 255) (ec48090_3697_1_967 p Q ((ec48090_3697_1_1005 p Q).2.2.2.2.1 (ec48090_3697_1_1010 p c Q h h_1)))) (ec48090_3697_1_915 p Q))))) (ec48090_3697_1_1006 p Q ec48090_3697_1_606 ec48090_3697_1_602 Bool.false Bool.true (ec48090_3697_1_1006 p Q ec48090_3697_1_571 ec48090_3697_1_589 Bool.false Bool.false (ec48090_3697_1_965 p c Q h (ec48090_3697_1_1004 p Q ec48090_3697_1_533 Bool.false (nat_lit 255) (ec48090_3697_1_949 p Q ((ec48090_3697_1_391 p).2.2.2.2.1 (ec48090_3697_1_1011 p c Q h h_1))))) (ec48090_3697_1_972 p Q (ec48090_3697_1_926 p Q (ec48090_3697_1_1004 p Q ec48090_3697_1_545 Bool.false (nat_lit 255) (ec48090_3697_1_912 p Q ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec48090_3697_1_361 p) (ec48090_3697_1_320 p) Bool.false (nat_lit 20) (nat_lit 1) (ec48090_3697_1_360 p) ((by decide +kernel))).1 (ec48090_3697_1_1012 p c Q h h_1))))))) (ec48090_3697_1_1006 p Q ec48090_3697_1_558 ec48090_3697_1_590 Bool.true Bool.false (ec48090_3697_1_980 p Q (ec48090_3697_1_1004 p Q ec48090_3697_1_454 Bool.true (nat_lit 255) (ec48090_3697_1_933 p Q (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec48090_3697_1_1008 p Q) (ec48090_3697_1_1007 p Q) (ec48090_3697_1_1009 p Q h_1) (ec48090_3697_1_644 p c Q h))))) (ec48090_3697_1_981 p c Q h (ec48090_3697_1_1006 p Q ec48090_3697_1_553 ec48090_3697_1_532 Bool.false Bool.false (ec48090_3697_1_1004 p Q ec48090_3697_1_552 Bool.false (nat_lit 255) (ec48090_3697_1_759 p Q ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec48090_3697_1_187 p) (ec48090_3697_1_220 p)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48090_3697_1_289 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48090_3697_1_289 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec48090_3697_1_295 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_293 p).2.2.2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_315 p) (ec48090_3697_1_295 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48090_3697_1_315 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48090_3697_1_315 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec48090_3697_1_320 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48090_3697_1_319 p).2.2.2.2 (ec48090_3697_1_1012 p c Q h h_1))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec48090_3697_1_315 p) (ec48090_3697_1_295 p) (ec48090_3697_1_457 p)))))))) (ec48090_3697_1_960 p Q))))))) ((by decide +kernel))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.ec48090_3697_1_1013_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.ec48090_3697_1_1013_q846_oai
