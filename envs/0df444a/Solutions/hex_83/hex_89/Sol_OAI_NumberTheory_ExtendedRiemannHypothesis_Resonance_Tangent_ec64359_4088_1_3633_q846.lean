-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec64359_4088_1_3633_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:57:24.003282+00:00
-- url     : https://prove2.me/submissions/f32182b8-9577-4bc6-bfcf-6ea22d6e1b18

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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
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
import Mathlib.Data.Finset.Defs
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
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Definitions.hex_3f.hex_54.Def_OAIQ846ER042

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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Zones
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# More estimates on tangent zones

In particular:
* Momenta within zones satisfy the fraction tolerance.
* Even the weaker pin error bound ensures a summand is in its wider strip.
* At contact points in the target, the precision margin covers the boost.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l} {i j : ℕ} {P Q : Plane}

private theorem ec64359_4088_1_162 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec64359_4088_1_276 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec64359_4088_1_282 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec64359_4088_1_399 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec64359_4088_1_395 q p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_395 q p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec64359_4088_1_395 q p)

private theorem ec64359_4088_1_492 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec64359_4088_1_384 ec64359_4088_1_87) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec64359_4088_1_87) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec64359_4088_1_87) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec64359_4088_1_384 ec64359_4088_1_87 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec64359_4088_1_600 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (y a b c : Real), @Eq Real (ec64359_4088_1_593 P) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_593 P) y) c :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec64359_4088_1_593 P)

private theorem ec64359_4088_1_602 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_593 P) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_593 P) c) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec64359_4088_1_593 P)

private theorem ec64359_4088_1_609 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_593 P) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_593 P) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec64359_4088_1_593 P)

private theorem ec64359_4088_1_616 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec64359_4088_1_391 (ec64359_4088_1_395 q p)) (ec64359_4088_1_395 q p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec64359_4088_1_391 (ec64359_4088_1_395 q p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec64359_4088_1_659 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec64359_4088_1_628 q p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_628 q p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec64359_4088_1_628 q p)

private theorem ec64359_4088_1_679 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec64359_4088_1_109 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_593 P) ec64359_4088_1_109) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_593 P) c) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec64359_4088_1_593 P) ec64359_4088_1_109

private theorem ec64359_4088_1_950 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec64359_4088_1_549) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec64359_4088_1_549 Bool.false (nat_lit 10000) (nat_lit 1) ec64359_4088_1_492

private theorem ec64359_4088_1_1235 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec64359_4088_1_628 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec64359_4088_1_395 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec64359_4088_1_628 q p) (ec64359_4088_1_395 q p) Bool.false (nat_lit 2) (nat_lit 0) (ec64359_4088_1_616 q p)

private theorem ec64359_4088_1_2042 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_623 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)

private theorem ec64359_4088_1_2045 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)

private theorem ec64359_4088_1_2055 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_623 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)

private theorem ec64359_4088_1_2056 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)

private theorem ec64359_4088_1_2063 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec64359_4088_1_2053 q p P)

private theorem ec64359_4088_1_2072 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_4088_1_2053 q p P)

private theorem ec64359_4088_1_2077 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_2053 q p P)

private theorem ec64359_4088_1_2086 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_4088_1_2053 q p P)

private theorem ec64359_4088_1_2090 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_2053 q p P)

private theorem ec64359_4088_1_2099 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_2053 q p P)

private theorem ec64359_4088_1_2125 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_1182 q p P) (ec64359_4088_1_966 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec64359_4088_1_593 P) (ec64359_4088_1_628 q p) (ec64359_4088_1_414 q p) (ec64359_4088_1_1182 q p P) (ec64359_4088_1_966 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec64359_4088_1_672 P (ec64359_4088_1_628 q p)) (ec64359_4088_1_1182 q p P) (ec64359_4088_1_1219 q p P) (ec64359_4088_1_600 P (ec64359_4088_1_628 q p) (ec64359_4088_1_769 P) (ec64359_4088_1_846 q p) (ec64359_4088_1_1219 q p P) (ec64359_4088_1_609 P) (ec64359_4088_1_659 q p) (ec64359_4088_1_679 P (ec64359_4088_1_846 q p) (ec64359_4088_1_846 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec64359_4088_1_846 q p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec64359_4088_1_628 q p) (ec64359_4088_1_593 P) (ec64359_4088_1_846 q p) (ec64359_4088_1_769 P) (ec64359_4088_1_1219 q p P) (ec64359_4088_1_659 q p) (ec64359_4088_1_609 P) (ec64359_4088_1_602 P (ec64359_4088_1_846 q p) ec64359_4088_1_109 (ec64359_4088_1_846 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec64359_4088_1_846 q p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec64359_4088_1_593 P) (nat_lit 2) (ec64359_4088_1_395 q p) (ec64359_4088_1_938 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec64359_4088_1_672 P (ec64359_4088_1_395 q p)) (ec64359_4088_1_938 q p P) (ec64359_4088_1_1100 q p P) (ec64359_4088_1_600 P (ec64359_4088_1_395 q p) (ec64359_4088_1_769 P) (ec64359_4088_1_533 q p) (ec64359_4088_1_1100 q p P) (ec64359_4088_1_609 P) (ec64359_4088_1_399 q p) (ec64359_4088_1_679 P (ec64359_4088_1_533 q p) (ec64359_4088_1_533 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec64359_4088_1_533 q p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec64359_4088_1_395 q p) (ec64359_4088_1_593 P) (ec64359_4088_1_533 q p) (ec64359_4088_1_769 P) (ec64359_4088_1_1100 q p P) (ec64359_4088_1_399 q p) (ec64359_4088_1_609 P) (ec64359_4088_1_602 P (ec64359_4088_1_533 q p) ec64359_4088_1_109 (ec64359_4088_1_533 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec64359_4088_1_533 q p)))))) (ec64359_4088_1_1235 q p)

private theorem ec64359_4088_1_2136 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_596 (ec64359_4088_1_2022 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_596 ec64359_4088_1_57 (ec64359_4088_1_2022 q p P) (ec64359_4088_1_2056 q p P)

private theorem ec64359_4088_1_2149 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_584 (ec64359_4088_1_1988 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_584 (ec64359_4088_1_416 q p) (ec64359_4088_1_1988 q p P) (ec64359_4088_1_2136 q p P)

private theorem ec64359_4088_1_2186 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) ec64359_4088_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_623 ec64359_4088_1_570) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2055 q p P ec64359_4088_1_570 ec64359_4088_1_50 (ec64359_4088_1_1982 q p P) (ec64359_4088_1_2149 q p P)

private theorem ec64359_4088_1_2191 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_570 (ec64359_4088_1_1982 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_570 ec64359_4088_1_50 (ec64359_4088_1_1982 q p P) (ec64359_4088_1_2149 q p P)

private theorem ec64359_4088_1_2194 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_623 ec64359_4088_1_570) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2042 q p P ec64359_4088_1_570 ec64359_4088_1_50 (ec64359_4088_1_1982 q p P) (ec64359_4088_1_2149 q p P)

private theorem ec64359_4088_1_2237 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_552 (ec64359_4088_1_1968 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_552 (ec64359_4088_1_450 q p) (ec64359_4088_1_1968 q p P) (ec64359_4088_1_2191 q p P)

private theorem ec64359_4088_1_2282 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_623 ec64359_4088_1_543) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2042 q p P ec64359_4088_1_543 ec64359_4088_1_56 (ec64359_4088_1_1958 q p P) (ec64359_4088_1_2237 q p P)

private theorem ec64359_4088_1_2289 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_543 (ec64359_4088_1_1958 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_543 ec64359_4088_1_56 (ec64359_4088_1_1958 q p P) (ec64359_4088_1_2237 q p P)

private theorem ec64359_4088_1_2292 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) ec64359_4088_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_623 ec64359_4088_1_543) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2055 q p P ec64359_4088_1_543 ec64359_4088_1_56 (ec64359_4088_1_1958 q p P) (ec64359_4088_1_2237 q p P)

private theorem ec64359_4088_1_2325 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) ec64359_4088_1_560 ec64359_4088_1_988 → @Eq Real ec64359_4088_1_560 ec64359_4088_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1094 ec64359_4088_1_988) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2063 q p P ec64359_4088_1_56 ec64359_4088_1_560 ec64359_4088_1_1094 ec64359_4088_1_988 (ec64359_4088_1_2282 q p P)

private theorem ec64359_4088_1_2338 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec64359_4088_1_50 ec64359_4088_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1165 ec64359_4088_1_1124) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2063 q p P ec64359_4088_1_96 ec64359_4088_1_50 ec64359_4088_1_1165 ec64359_4088_1_1124 (ec64359_4088_1_2099 q p P ec64359_4088_1_57 ec64359_4088_1_1154 (nat_lit 4) (ec64359_4088_1_2042 q p P ec64359_4088_1_596 ec64359_4088_1_57 (ec64359_4088_1_2022 q p P) (ec64359_4088_1_2056 q p P))) (ec64359_4088_1_2186 q p P)

private theorem ec64359_4088_1_2343 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1165 ec64359_4088_1_1124) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2338 q p P ec64359_4088_1_162

private theorem ec64359_4088_1_2357 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_526 (ec64359_4088_1_1949 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_526 (ec64359_4088_1_419 q p) (ec64359_4088_1_1949 q p P) (ec64359_4088_1_2289 q p P)

private theorem ec64359_4088_1_2377 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.mul (Nat.succ (nat_lit 8191999)) ec64359_4088_1_1544) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2077 q p P ec64359_4088_1_1544 Bool.false (nat_lit 8191999) (ec64359_4088_1_2343 q p P)

private theorem ec64359_4088_1_2405 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_510 (ec64359_4088_1_1930 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_510 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1930 q p P) (ec64359_4088_1_2357 q p P)

private theorem ec64359_4088_1_2414 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) ec64359_4088_1_1423 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1560 ec64359_4088_1_1423) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2090 q p P ec64359_4088_1_1560 ec64359_4088_1_1423 Bool.false Bool.false (ec64359_4088_1_2377 q p P)

private theorem ec64359_4088_1_2447 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_484 (ec64359_4088_1_1923 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_484 (ec64359_4088_1_72 q p) (ec64359_4088_1_1923 q p P) (ec64359_4088_1_2405 q p P)

private theorem ec64359_4088_1_2514 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) ec64359_4088_1_560 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_623 ec64359_4088_1_480) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2055 q p P ec64359_4088_1_480 ec64359_4088_1_560 (ec64359_4088_1_1917 q p P) (ec64359_4088_1_2447 q p P)

private theorem ec64359_4088_1_2523 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_480 (ec64359_4088_1_1917 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_480 ec64359_4088_1_560 (ec64359_4088_1_1917 q p P) (ec64359_4088_1_2447 q p P)

private theorem ec64359_4088_1_2571 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_453 (ec64359_4088_1_1912 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_453 ec64359_4088_1_55 (ec64359_4088_1_1912 q p P) (ec64359_4088_1_2523 q p P)

private theorem ec64359_4088_1_2579 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_623 ec64359_4088_1_453) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2042 q p P ec64359_4088_1_453 ec64359_4088_1_55 (ec64359_4088_1_1912 q p P) (ec64359_4088_1_2523 q p P)

private theorem ec64359_4088_1_2593 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec64359_4088_1_55)) (Nat.mul (nat_lit 4) ec64359_4088_1_963) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2099 q p P ec64359_4088_1_55 ec64359_4088_1_963 (nat_lit 4) (ec64359_4088_1_2579 q p P)

private theorem ec64359_4088_1_2608 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_938 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_623 ec64359_4088_1_431) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2042 q p P ec64359_4088_1_431 (ec64359_4088_1_938 q p P) (ec64359_4088_1_1895 q p P) (ec64359_4088_1_2571 q p P)

private theorem ec64359_4088_1_2610 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_431 (ec64359_4088_1_1895 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_431 (ec64359_4088_1_938 q p P) (ec64359_4088_1_1895 q p P) (ec64359_4088_1_2571 q p P)

private theorem ec64359_4088_1_2629 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_50) ec64359_4088_1_1132 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec64359_4088_1_102 ec64359_4088_1_50)) (Nat.add ec64359_4088_1_984 ec64359_4088_1_1132) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec64359_4088_1_2053 q p P) ec64359_4088_1_102 ec64359_4088_1_50 ec64359_4088_1_984 ec64359_4088_1_1132 (ec64359_4088_1_2593 q p P)

private theorem ec64359_4088_1_2634 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec64359_4088_1_938 q p P))) (Nat.mul (nat_lit 2) ec64359_4088_1_941) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2099 q p P (ec64359_4088_1_938 q p P) ec64359_4088_1_941 (nat_lit 2) (ec64359_4088_1_2608 q p P)

private theorem ec64359_4088_1_2655 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_409 (ec64359_4088_1_1869 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_409 (ec64359_4088_1_420 q p) (ec64359_4088_1_1869 q p P) (ec64359_4088_1_2610 q p P)

private theorem ec64359_4088_1_2680 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (ec64359_4088_1_1182 q p P) ec64359_4088_1_889 → @Eq Real (ec64359_4088_1_1182 q p P) (ec64359_4088_1_966 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_958 ec64359_4088_1_889) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2063 q p P (ec64359_4088_1_966 q p P) (ec64359_4088_1_1182 q p P) ec64359_4088_1_958 ec64359_4088_1_889 (ec64359_4088_1_2634 q p P)

private theorem ec64359_4088_1_2708 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_377 (ec64359_4088_1_1851 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_377 (ec64359_4088_1_595 P) (ec64359_4088_1_1851 q p P) (ec64359_4088_1_2655 q p P)

private theorem ec64359_4088_1_2756 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (ec64359_4088_1_1182 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_623 ec64359_4088_1_363) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2055 q p P ec64359_4088_1_363 (ec64359_4088_1_1182 q p P) (ec64359_4088_1_1842 q p P) (ec64359_4088_1_2708 q p P)

private theorem ec64359_4088_1_2760 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_363 (ec64359_4088_1_1842 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_363 (ec64359_4088_1_1182 q p P) (ec64359_4088_1_1842 q p P) (ec64359_4088_1_2708 q p P)

private theorem ec64359_4088_1_2809 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_351 (ec64359_4088_1_1814 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_351 (ec64359_4088_1_454 q p) (ec64359_4088_1_1814 q p P) (ec64359_4088_1_2760 q p P)

private theorem ec64359_4088_1_2843 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_317 (ec64359_4088_1_1791 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_317 (ec64359_4088_1_458 q p) (ec64359_4088_1_1791 q p P) (ec64359_4088_1_2809 q p P)

private theorem ec64359_4088_1_2861 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec64359_4088_1_102 ec64359_4088_1_50)) (Nat.add ec64359_4088_1_984 ec64359_4088_1_1132) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2629 q p P (ec64359_4088_1_2194 q p P)

private theorem ec64359_4088_1_2907 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_403) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_623 ec64359_4088_1_266) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2042 q p P ec64359_4088_1_266 ec64359_4088_1_403 (ec64359_4088_1_1787 q p P) (ec64359_4088_1_2843 q p P)

private theorem ec64359_4088_1_2924 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) ec64359_4088_1_56 ec64359_4088_1_1087 → @Eq Real ec64359_4088_1_56 ec64359_4088_1_265 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1457 ec64359_4088_1_1087) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2063 q p P ec64359_4088_1_265 ec64359_4088_1_56 ec64359_4088_1_1457 ec64359_4088_1_1087 (ec64359_4088_1_2861 q p P)

private theorem ec64359_4088_1_2928 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec64359_4088_1_560 ec64359_4088_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1094 ec64359_4088_1_988) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2325 q p P (ec64359_4088_1_2514 q p P)

private theorem ec64359_4088_1_2937 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1094 ec64359_4088_1_988) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2928 q p P ec64359_4088_1_950

private theorem ec64359_4088_1_2950 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec64359_4088_1_403)) (Nat.mul (nat_lit 594) ec64359_4088_1_787) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2099 q p P ec64359_4088_1_403 ec64359_4088_1_787 (nat_lit 594) (ec64359_4088_1_2907 q p P)

private theorem ec64359_4088_1_2969 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.mul (Nat.succ (nat_lit 8191999)) ec64359_4088_1_1427) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2077 q p P ec64359_4088_1_1427 Bool.false (nat_lit 8191999) (ec64359_4088_1_2937 q p P)

private theorem ec64359_4088_1_3009 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) ec64359_4088_1_90 ec64359_4088_1_1172 → @LE.le Real Real.instLE ec64359_4088_1_436 ec64359_4088_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_830 ec64359_4088_1_1172) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2072 q p P ec64359_4088_1_436 ec64359_4088_1_90 ec64359_4088_1_830 ec64359_4088_1_1172 (ec64359_4088_1_2950 q p P)

private theorem ec64359_4088_1_3146 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec64359_4088_1_436 ec64359_4088_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_830 ec64359_4088_1_1172) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3009 q p P (ec64359_4088_1_2086 q p P ec64359_4088_1_57 ec64359_4088_1_1159 (nat_lit 256) (ec64359_4088_1_2055 q p P ec64359_4088_1_596 ec64359_4088_1_57 (ec64359_4088_1_2022 q p P) (ec64359_4088_1_2056 q p P)))

private theorem ec64359_4088_1_3151 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_830 ec64359_4088_1_1172) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3146 q p P ec64359_4088_1_282

private theorem ec64359_4088_1_3180 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.mul (Nat.succ (nat_lit 127999)) ec64359_4088_1_1399) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2077 q p P ec64359_4088_1_1399 Bool.false (nat_lit 127999) (ec64359_4088_1_3151 q p P)

private theorem ec64359_4088_1_3239 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec64359_4088_1_56 ec64359_4088_1_265 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1457 ec64359_4088_1_1087) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2924 q p P (ec64359_4088_1_2292 q p P)

private theorem ec64359_4088_1_3245 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1457 ec64359_4088_1_1087) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3239 q p P ec64359_4088_1_276

private theorem ec64359_4088_1_3272 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.mul (Nat.succ (nat_lit 8191999)) ec64359_4088_1_1624) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2077 q p P ec64359_4088_1_1624 Bool.false (nat_lit 8191999) (ec64359_4088_1_3245 q p P)

private theorem ec64359_4088_1_3287 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) ec64359_4088_1_1685 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1630 ec64359_4088_1_1685) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2090 q p P ec64359_4088_1_1630 ec64359_4088_1_1685 Bool.false Bool.false (ec64359_4088_1_3272 q p P)

private theorem ec64359_4088_1_3327 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_1182 q p P) (ec64359_4088_1_966 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_958 ec64359_4088_1_889) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2680 q p P (ec64359_4088_1_2756 q p P)

private theorem ec64359_4088_1_3348 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_958 ec64359_4088_1_889) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3327 q p P (ec64359_4088_1_2125 q p P)

private theorem ec64359_4088_1_3371 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.mul (Nat.succ (nat_lit 1)) ec64359_4088_1_1327) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2077 q p P ec64359_4088_1_1327 Bool.false (nat_lit 1) (ec64359_4088_1_3348 q p P)

private theorem ec64359_4088_1_3376 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1560 ec64359_4088_1_1423) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2414 q p P (ec64359_4088_1_3180 q p P)

private theorem ec64359_4088_1_3394 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) ec64359_4088_1_1448 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1339 ec64359_4088_1_1448) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2090 q p P ec64359_4088_1_1339 ec64359_4088_1_1448 Bool.false Bool.false (ec64359_4088_1_3371 q p P)

private theorem ec64359_4088_1_3498 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1339 ec64359_4088_1_1448) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3394 q p P (ec64359_4088_1_2969 q p P)

private theorem ec64359_4088_1_3506 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) ec64359_4088_1_1780 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1656 ec64359_4088_1_1780) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2090 q p P ec64359_4088_1_1656 ec64359_4088_1_1780 Bool.false Bool.false (ec64359_4088_1_3498 q p P)

private theorem ec64359_4088_1_3568 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1630 ec64359_4088_1_1685) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3287 q p P (ec64359_4088_1_3376 q p P)

private theorem ec64359_4088_1_3628 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1656 ec64359_4088_1_1780) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3506 q p P (ec64359_4088_1_3568 q p P)

private theorem ec64359_4088_1_3633_q846_oai :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) ec64359_4088_1_1903 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1864 ec64359_4088_1_1903) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2090 q p P ec64359_4088_1_1864 ec64359_4088_1_1903 Bool.false Bool.true (ec64359_4088_1_3628 q p P)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec64359_4088_1_3633_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec64359_4088_1_3633_q846_oai
