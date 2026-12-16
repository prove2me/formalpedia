-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.exists_good_freq_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:39:51.267353+00:00
-- url     : https://prove2.me/submissions/bf3090f9-83db-429b-8061-d91345cc4c60

import Lean
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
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
import Definitions.hex_0d.hex_d3.Def_OAIQ846ER010
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035
import Theorems.hex_78.hex_51.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Bits_ec45655_2140_1_1880_q846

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem exp_false (x : ℝ) : 0 < Real.exp x ∧ L false (Real.exp x) = x := by simp [L_eq, den, Real.exp_pos]

theorem pow_rules (b : Bool) (x : ℝ) (n : ℕ) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = (n : ℝ) * L b x ∧
    ((n : ℝ) ≤ 0 → x ^ n = 1) ∧
    (0 ≤ x → x ≤ 0 → 0 < (n : ℝ) → x ^ n = 0) := by
  refine ⟨fun h => pow_nonneg h _, fun h => pow_pos h _, ?_, ?_, ?_⟩
  · rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]
  · simp +contextual
  · intro h k l
    rw [le_antisymm k h, zero_pow (Nat.cast_pos.mp l).ne']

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
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Cuts
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cut generation for `scl`

Consider the linear relaxation, which has logarithm variables as well
as the original ones, with some interactions (e.g., for an input
inequality we might have the corresponding log inequality; also, products
lead to linear relations among logs).

Imagine that our problem is unsatisfiable *because* of some dominance
situation: a quantity wins by order of magnitude (as seen looking at logs),
but it's required to be no more than some combination of losers. If the LP
has a feasible assignment, look for cuts to move it towards recognizing
such a conflict.

Basic rule, for positive p:
`0 < x → p*x ≤ y → L x + L p ≤ L y`
and variants for strict inequalities and signs. Choices of p (the "grid"):
powers of two, and coefficients from the diagram (helps with precision,
especially near equality).

Where the cuts come from:

* Take a known linear constraint. Consider each losing-side vs winning-side
  comparison that it suggests (using the model to handle signs), say
  `a x ≤ ∑ bᵢ yᵢ` with all positive. Allocate the budget a among
  the payers: try to choose pᵢ on the grid with
  `∑ bᵢ pᵢ ≤ a` such that
  `L yᵢ < L x + L pᵢ` in the model for all i.
  In a genuine solution that would give a contradiction by strict
  monotonicity of log (`yᵢ < pᵢ x`). In the model, at least one
  pair must violate a log comparison rule. Add candidate cuts for such
  comparisons.
* We don't do this exactly as described. E.g., allowing non-strict
  comparison, missing logs, setting some budget aside in case of sign
  changes. We try a uniform allocation first and favor cuts for clear-cut
  dominance situations.
* Cancellation is important. E.g., maybe one doesn't see the dominance
  situation until some other, even larger, terms cancel out. Consider
  not just raw constraints: work in sparse normal form modulo equalities
  (`Span`); also do some sparse Fourier–Motzkin.
* Earlier (`eager`) we also try deriving some log inequalities without
  waiting for a conflict: synchronize intervals (comparing to the unit);
  and look for simple situations involving sums where one can lift a
  comparison losing (say) a factor of two. Useful because in a nested
  situation, such liftings themselves lead to interesting linear constraints
  and we might want to take logs yet again.
* Other ideas include global search for severe discrepancies, and cuts from
  linear algebra on families of products (`Project`).

All heuristic, no expectation of completeness.
-/


/-!
# Perspective cuts

Suppose diagram terms include x and d*x, for a family of x's and
a common d > 0. These two lists should be on the same ray, so any
linear comparison between the x's should hold also between the d*x's
and conversely.

We generate candidates from known linear constraints. To increase
coverage, use linear algebra to test if their normalized forms (mod
known equalities) live in the relevant span.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Project

section
variable (d x y a b : ℝ) (e : d * x = a) (f : d * y = b)
include e f

theorem posLt (p : 0 < d) (h : x < y) : a < b := by rw [← e, ← f]; gcongr
end

end OAI.NumberTheory.Transcendence.Arith.Scl.Project
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Bits_Chunks
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job.comap_letter _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frequency bands for the high-digit low signals

One low signal per clock bit and per chunk. The dilation `l` in the tag test
selects a chunk; for that chunk, the scale condition on
the horizontal frequency forces `l * s` inside our low band, as in (a:band) of
the ERH paper. We use ratio 16 instead of 2 for the chunks.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits

variable (p : Params)

private theorem ec45655_1316_1_24 :
    ∀ (i n : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_1316_1_14 i) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_1316_1_14 i) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) y) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec45655_1316_1_14 i)

private theorem ec45655_1316_1_25 :
    ∀ (i : Nat), @Eq Real (ec45655_1316_1_14 i) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_1316_1_14 i) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec45655_1316_1_14 i)

private theorem ec45655_1316_1_43 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B_lower p)

private theorem ec45655_1316_1_47 :
    ∀ (u l : Real), And (@LE.le Real Real.instLE l (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE l (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE u (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l u)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) l → @LE.le Real Real.instLE l (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE u (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l u) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false l) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false u))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l u) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false l) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false u))))))) :=
  fun (u l : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false l u).2.2.2.2.2.2

private theorem ec45655_1316_1_70 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec45655_1316_1_21) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec45655_1316_1_21 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q_lower p)

private theorem ec45655_1316_1_113 :
    ∀ (i : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec45655_1316_1_108 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec45655_1316_1_108 i)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec45655_1316_1_108 i)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec45655_1316_1_108))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec45655_1316_1_108 i) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec45655_1316_1_108 → @LE.le Real Real.instLE ec45655_1316_1_108 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast i) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec45655_1316_1_108 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (i : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec45655_1316_1_108 i).2

private theorem ec45655_1316_1_118 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec45655_1316_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1000000) ec45655_1316_1_35)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec45655_1316_1_51 ec45655_1316_1_35 Bool.false (nat_lit 1000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec45655_1316_1_21)

private theorem ec45655_1316_1_140 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_1316_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119

private theorem ec45655_1316_1_144 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119 ec45655_1316_1_26 ec45655_1316_1_119 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119

private theorem ec45655_1316_1_145 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119

private theorem ec45655_1316_1_164 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_1316_1_44 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146

private theorem ec45655_1316_1_165 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_44 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146

private theorem ec45655_1316_1_166 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146 ec45655_1316_1_44 ec45655_1316_1_146 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146

private theorem ec45655_1316_1_167 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3104) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146

private theorem ec45655_1316_1_169 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_168 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec45655_1316_1_168

private theorem ec45655_1316_1_170 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec45655_1316_1_168

private theorem ec45655_1316_1_173 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec45655_1316_1_168 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec45655_1316_1_168 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec45655_1316_1_168

private theorem ec45655_1316_1_175 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_1316_1_28 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156

private theorem ec45655_1316_1_176 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_28 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156

private theorem ec45655_1316_1_177 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156 ec45655_1316_1_28 ec45655_1316_1_156 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156

private theorem ec45655_1316_1_190 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184

private theorem ec45655_1316_1_191 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_1316_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184

private theorem ec45655_1316_1_192 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185 ec45655_1316_1_41 ec45655_1316_1_185 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185

private theorem ec45655_1316_1_195 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_41 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185

private theorem ec45655_1316_1_196 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 476) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184

private theorem ec45655_1316_1_197 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184 ec45655_1316_1_39 ec45655_1316_1_184 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184

private theorem ec45655_1316_1_198 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185

private theorem ec45655_1316_1_199 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_1316_1_41 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185

private theorem ec45655_1316_1_200 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_194 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_194 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec45655_1316_1_194

private theorem ec45655_1316_1_201 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec45655_1316_1_193

private theorem ec45655_1316_1_202 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_194 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_194 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec45655_1316_1_194

private theorem ec45655_1316_1_203 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_193 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec45655_1316_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec45655_1316_1_193

private theorem ec45655_1316_1_216 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119 ec45655_1316_1_5 ec45655_1316_1_85 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119 ec45655_1316_1_5 ec45655_1316_1_51 ec45655_1316_1_85 ec45655_1316_1_144

private theorem ec45655_1316_1_229 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146 ec45655_1316_1_23 ec45655_1316_1_109 :=
  ec45655_1316_1_167 ec45655_1316_1_23 ec45655_1316_1_13 ec45655_1316_1_109 ec45655_1316_1_166

private theorem ec45655_1316_1_231 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156 ec45655_1316_1_2 ec45655_1316_1_117 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156 ec45655_1316_1_2 ec45655_1316_1_35 ec45655_1316_1_117 ec45655_1316_1_177

private theorem ec45655_1316_1_236 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185 ec45655_1316_1_20 ec45655_1316_1_159 :=
  ec45655_1316_1_198 ec45655_1316_1_20 ec45655_1316_1_13 ec45655_1316_1_159 ec45655_1316_1_192

private theorem ec45655_1316_1_237 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184 ec45655_1316_1_19 ec45655_1316_1_160 :=
  ec45655_1316_1_196 ec45655_1316_1_19 ec45655_1316_1_16 ec45655_1316_1_160 ec45655_1316_1_197

private theorem ec45655_1316_1_240 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146 ec45655_1316_1_4 ec45655_1316_1_71 :=
  ec45655_1316_1_167 ec45655_1316_1_4 ec45655_1316_1_16 ec45655_1316_1_71 ec45655_1316_1_229

private theorem ec45655_1316_1_248 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184 ec45655_1316_1_6 ec45655_1316_1_83 :=
  ec45655_1316_1_196 ec45655_1316_1_6 ec45655_1316_1_112 ec45655_1316_1_83 ec45655_1316_1_237

private theorem ec45655_1316_1_249 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185 ec45655_1316_1_12 ec45655_1316_1_74 :=
  ec45655_1316_1_198 ec45655_1316_1_12 ec45655_1316_1_111 ec45655_1316_1_74 ec45655_1316_1_236

private theorem ec45655_1316_1_254 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_1316_1_124 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)

private theorem ec45655_1316_1_255 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)

private theorem ec45655_1316_1_257 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)

private theorem ec45655_1316_1_258 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_124 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)

private theorem ec45655_1316_1_259 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) y l_1 → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add k l_1) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec45655_1316_1_256 p u l i)

private theorem ec45655_1316_1_260 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i k l_1 : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) l_1 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add k l_1) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec45655_1316_1_256 p u l i)

private theorem ec45655_1316_1_261 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec45655_1316_1_256 p u l i)

private theorem ec45655_1316_1_262 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec45655_1316_1_256 p u l i)

private theorem ec45655_1316_1_263 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) y l_1 → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add k l_1) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec45655_1316_1_256 p u l i)

private theorem ec45655_1316_1_265 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) y l_1 → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add k l_1) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec45655_1316_1_256 p u l i)

private theorem ec45655_1316_1_266 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) y l_1 → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add k l_1) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec45655_1316_1_256 p u l i)

private theorem ec45655_1316_1_269 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_116 (ec45655_1316_1_252 p u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_116 (ec45655_1316_1_14 i) (ec45655_1316_1_252 p u l i) (ec45655_1316_1_255 p u l i)

private theorem ec45655_1316_1_270 :
    ∀ (i : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec45655_1316_1_108 i) :=
  fun (i : Nat) ↦ (ec45655_1316_1_113 i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156 (Nat.add ec45655_1316_1_98 ec45655_1316_1_106) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_1316_1_108 (nat_lit 0) (ec45655_1316_1_37 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec45655_1316_1_174) (ec45655_1316_1_175 (nat_lit 1) ec45655_1316_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) ec45655_1316_1_231) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec45655_1316_1_174 ec45655_1316_1_98 ec45655_1316_1_106 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec45655_1316_1_174 ec45655_1316_1_78 Bool.true (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec45655_1316_1_174 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_1316_1_35 (nat_lit 0) ec45655_1316_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec45655_1316_1_174) (ec45655_1316_1_176 ec45655_1316_1_2 ec45655_1316_1_35 ec45655_1316_1_117 ec45655_1316_1_177) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec45655_1316_1_174 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) ec45655_1316_1_35) ec45655_1316_1_108 ec45655_1316_1_72 ec45655_1316_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec45655_1316_1_174 ec45655_1316_1_35 ec45655_1316_1_66 (nat_lit 16) (ec45655_1316_1_175 ec45655_1316_1_2 ec45655_1316_1_35 ec45655_1316_1_117 ec45655_1316_1_177)) (ec45655_1316_1_176 (nat_lit 1) ec45655_1316_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) ec45655_1316_1_231) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec45655_1316_1_108 ec45655_1316_1_35 Bool.false (nat_lit 16) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16))))))

private theorem ec45655_1316_1_271 :
    ∀ (u l : Real) (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_1316_1_114 u l) :=
  fun (u l : Real) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_1316_1_152 i) (ec45655_1316_1_114 u l) (ec45655_1316_1_270 i) hi

private theorem ec45655_1316_1_272 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)) (ec45655_1316_1_17 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_124 ec45655_1316_1_110) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_258 p u l i ec45655_1316_1_110 (ec45655_1316_1_17 p) (ec45655_1316_1_250 p u l i) (ec45655_1316_1_269 p u l i)

private theorem ec45655_1316_1_273 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_110 (ec45655_1316_1_250 p u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_110 (ec45655_1316_1_17 p) (ec45655_1316_1_250 p u l i) (ec45655_1316_1_269 p u l i)

private theorem ec45655_1316_1_274 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_107 (ec45655_1316_1_246 p u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_107 (ec45655_1316_1_27 p) (ec45655_1316_1_246 p u l i) (ec45655_1316_1_273 p u l i)

private theorem ec45655_1316_1_275 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_104 (ec45655_1316_1_244 p u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_104 ec45655_1316_1_51 (ec45655_1316_1_244 p u l i) (ec45655_1316_1_274 p u l i)

private theorem ec45655_1316_1_276 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_99 (ec45655_1316_1_243 p u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_99 (ec45655_1316_1_45 p) (ec45655_1316_1_243 p u l i) (ec45655_1316_1_275 p u l i)

private theorem ec45655_1316_1_277 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_90 (ec45655_1316_1_235 u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_90 (ec45655_1316_1_49 p) (ec45655_1316_1_235 u l i) (ec45655_1316_1_276 p u l i)

private theorem ec45655_1316_1_278 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)) (ec45655_1316_1_3 u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_124 ec45655_1316_1_76) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_258 p u l i ec45655_1316_1_76 (ec45655_1316_1_3 u) (ec45655_1316_1_234 u l i) (ec45655_1316_1_277 p u l i)

private theorem ec45655_1316_1_279 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_76 (ec45655_1316_1_234 u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_76 (ec45655_1316_1_3 u) (ec45655_1316_1_234 u l i) (ec45655_1316_1_277 p u l i)

private theorem ec45655_1316_1_280 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_59 (ec45655_1316_1_232 u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_59 (ec45655_1316_1_11 l) (ec45655_1316_1_232 u l i) (ec45655_1316_1_279 p u l i)

private theorem ec45655_1316_1_281 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_40 (ec45655_1316_1_222 i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_40 (ec45655_1316_1_120 u l) (ec45655_1316_1_222 i) (ec45655_1316_1_280 p u l i)

private theorem ec45655_1316_1_282 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_18 (ec45655_1316_1_189 i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_18 (ec45655_1316_1_148 i) (ec45655_1316_1_189 i) (ec45655_1316_1_281 p u l i)

private theorem ec45655_1316_1_283 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_7 ec45655_1316_1_88 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_257 p u l i ec45655_1316_1_7 (ec45655_1316_1_157 i) ec45655_1316_1_88 (ec45655_1316_1_282 p u l i)

private theorem ec45655_1316_1_284 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_137 ec45655_1316_1_179) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_266 p u l i ec45655_1316_1_48 ec45655_1316_1_51 ec45655_1316_1_137 ec45655_1316_1_179 (ec45655_1316_1_262 p u l i ec45655_1316_1_35 ec45655_1316_1_127 (nat_lit 1000000) (ec45655_1316_1_254 p u l i (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 76001704)) (ec45655_1316_1_283 p u l i))) (ec45655_1316_1_258 p u l i ec45655_1316_1_104 ec45655_1316_1_51 (ec45655_1316_1_244 p u l i) (ec45655_1316_1_274 p u l i)) ec45655_1316_1_118

private theorem ec45655_1316_1_285 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.mul (Nat.succ (nat_lit 18)) ec45655_1316_1_210) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_261 p u l i ec45655_1316_1_210 Bool.false (nat_lit 18) (ec45655_1316_1_284 p u l i)

private theorem ec45655_1316_1_286 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → ∀ (l : Real), @LE.le Real Real.instLE l u → ∀ (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_155 ec45655_1316_1_158) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (l : Real) (hl' : @LE.le Real Real.instLE l u) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ ec45655_1316_1_265 p u l i (ec45655_1316_1_11 l) (ec45655_1316_1_3 u) ec45655_1316_1_155 ec45655_1316_1_158 (ec45655_1316_1_254 p u l i ec45655_1316_1_59 (ec45655_1316_1_11 l) (ec45655_1316_1_232 u l i) (ec45655_1316_1_279 p u l i)) (ec45655_1316_1_278 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false l u hl' (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe l OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le l OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec45655_1316_1_114 u l) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le l OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec45655_1316_1_114 u l) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec45655_1316_1_47 u l).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero u hu)) (ec45655_1316_1_271 u l i hi))))

private theorem ec45655_1316_1_287 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) ec45655_1316_1_241 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_211 ec45655_1316_1_241) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_260 p u l i ec45655_1316_1_211 ec45655_1316_1_241 Bool.false Bool.false (ec45655_1316_1_285 p u l i)

private theorem ec45655_1316_1_288 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → ∀ (l : Real), @LE.le Real Real.instLE l u → ∀ (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.mul (Nat.succ (nat_lit 24)) ec45655_1316_1_209) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (l : Real) (hl' : @LE.le Real Real.instLE l u) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ ec45655_1316_1_261 p u l i ec45655_1316_1_209 Bool.false (nat_lit 24) (ec45655_1316_1_286 p u hu l hl' i hi)

private theorem ec45655_1316_1_289 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → ∀ (l : Real), @LE.le Real Real.instLE l u → ∀ (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) ec45655_1316_1_218 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_212 ec45655_1316_1_218) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (l : Real) (hl' : @LE.le Real Real.instLE l u) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ ec45655_1316_1_260 p u l i ec45655_1316_1_212 ec45655_1316_1_218 Bool.false Bool.true (ec45655_1316_1_288 p u hu l hl' i hi)

private theorem ec45655_1316_1_290 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @LE.le Real Real.instLE (ec45655_1316_1_157 i) (ec45655_1316_1_120 u l) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_134 ec45655_1316_1_150) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_265 p u l i (ec45655_1316_1_157 i) (ec45655_1316_1_120 u l) ec45655_1316_1_134 ec45655_1316_1_150 (ec45655_1316_1_254 p u l i ec45655_1316_1_7 (ec45655_1316_1_157 i) ec45655_1316_1_88 (ec45655_1316_1_282 p u l i)) (ec45655_1316_1_258 p u l i ec45655_1316_1_40 (ec45655_1316_1_120 u l) (ec45655_1316_1_222 i) (ec45655_1316_1_280 p u l i))

private theorem ec45655_1316_1_291 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @Eq Real (ec45655_1316_1_157 i) (ec45655_1316_1_148 i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_143 ec45655_1316_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_266 p u l i (ec45655_1316_1_148 i) (ec45655_1316_1_157 i) ec45655_1316_1_143 ec45655_1316_1_136 (ec45655_1316_1_254 p u l i ec45655_1316_1_18 (ec45655_1316_1_148 i) (ec45655_1316_1_189 i) (ec45655_1316_1_281 p u l i)) (ec45655_1316_1_258 p u l i ec45655_1316_1_7 (ec45655_1316_1_157 i) ec45655_1316_1_88 (ec45655_1316_1_282 p u l i))

private theorem ec45655_1316_1_292 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_143 ec45655_1316_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_291 p u l i (ec45655_1316_1_113 i).2.1

private theorem ec45655_1316_1_293 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.mul (Nat.succ (nat_lit 24)) ec45655_1316_1_204) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_261 p u l i ec45655_1316_1_204 Bool.false (nat_lit 24) (ec45655_1316_1_292 p u l i)

private theorem ec45655_1316_1_294 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_134 ec45655_1316_1_150) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ ec45655_1316_1_290 p u l i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec45655_1316_1_152 i) (ec45655_1316_1_114 u l) hi (ec45655_1316_1_270 i))

private theorem ec45655_1316_1_295 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.mul (Nat.succ (nat_lit 24)) ec45655_1316_1_205) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ ec45655_1316_1_261 p u l i ec45655_1316_1_205 Bool.false (nat_lit 24) (ec45655_1316_1_294 p u l i hi)

private theorem ec45655_1316_1_296 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_147 ec45655_1316_1_223) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_260 p u l i ec45655_1316_1_147 ec45655_1316_1_223 Bool.true Bool.false (ec45655_1316_1_261 p u l i ec45655_1316_1_135 Bool.true (nat_lit 18999999) (ec45655_1316_1_259 p u l i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_1316_1_35 (nat_lit 0) ec45655_1316_1_129 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec45655_1316_1_256 p u l i)) (ec45655_1316_1_258 p u l i (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 76001704)) (ec45655_1316_1_283 p u l i)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec45655_1316_1_261 p u l i ec45655_1316_1_220 Bool.false (nat_lit 18) (ec45655_1316_1_265 p u l i ec45655_1316_1_51 (ec45655_1316_1_27 p) ec45655_1316_1_178 ec45655_1316_1_181 (ec45655_1316_1_254 p u l i ec45655_1316_1_104 ec45655_1316_1_51 (ec45655_1316_1_244 p u l i) (ec45655_1316_1_274 p u l i)) (ec45655_1316_1_258 p u l i ec45655_1316_1_107 (ec45655_1316_1_27 p) (ec45655_1316_1_246 p u l i) (ec45655_1316_1_273 p u l i)) (ec45655_1316_1_70 p)))

private theorem ec45655_1316_1_297 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) ec45655_1316_1_230 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_207 ec45655_1316_1_230) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ ec45655_1316_1_260 p u l i ec45655_1316_1_207 ec45655_1316_1_230 Bool.false Bool.false (ec45655_1316_1_295 p u l i hi)

private theorem ec45655_1316_1_298 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @Eq Real (ec45655_1316_1_120 u l) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_1316_1_11 l) (ec45655_1316_1_3 u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_149 ec45655_1316_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_263 p u l i (ec45655_1316_1_120 u l) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_1316_1_11 l) (ec45655_1316_1_3 u)) ec45655_1316_1_149 ec45655_1316_1_208 (ec45655_1316_1_254 p u l i ec45655_1316_1_40 (ec45655_1316_1_120 u l) (ec45655_1316_1_222 i) (ec45655_1316_1_280 p u l i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec45655_1316_1_256 p u l i) (ec45655_1316_1_11 l) (ec45655_1316_1_3 u) ec45655_1316_1_154 ec45655_1316_1_158 (ec45655_1316_1_258 p u l i ec45655_1316_1_59 (ec45655_1316_1_11 l) (ec45655_1316_1_232 u l i) (ec45655_1316_1_279 p u l i)) (ec45655_1316_1_278 p u l i))

private theorem ec45655_1316_1_299 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) → ∀ (l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_221 ec45655_1316_1_215) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (hu' : @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (l : Real) (i : Nat) ↦ ec45655_1316_1_260 p u l i ec45655_1316_1_221 ec45655_1316_1_215 Bool.false Bool.false (ec45655_1316_1_261 p u l i ec45655_1316_1_219 Bool.false (nat_lit 49) (ec45655_1316_1_263 p u l i (ec45655_1316_1_49 p) (ec45655_1316_1_17 p) ec45655_1316_1_162 ec45655_1316_1_183 (ec45655_1316_1_254 p u l i ec45655_1316_1_90 (ec45655_1316_1_49 p) (ec45655_1316_1_235 u l i) (ec45655_1316_1_276 p u l i)) (ec45655_1316_1_272 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec45655_1316_1_17 p)).2)) (ec45655_1316_1_261 p u l i ec45655_1316_1_213 Bool.false (nat_lit 49) (ec45655_1316_1_265 p u l i (ec45655_1316_1_3 u) (ec45655_1316_1_45 p) ec45655_1316_1_161 ec45655_1316_1_172 (ec45655_1316_1_254 p u l i ec45655_1316_1_76 (ec45655_1316_1_3 u) (ec45655_1316_1_234 u l i) (ec45655_1316_1_277 p u l i)) (ec45655_1316_1_258 p u l i ec45655_1316_1_99 (ec45655_1316_1_45 p) (ec45655_1316_1_243 p u l i) (ec45655_1316_1_275 p u l i)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false u (ec45655_1316_1_22 p) hu' hu)))

private theorem ec45655_1316_1_300 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_149 ec45655_1316_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ ec45655_1316_1_298 p u l i ((ec45655_1316_1_47 u l).2.2.2.2.1 (ec45655_1316_1_271 u l i hi))

private theorem ec45655_1316_1_301 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.mul (Nat.succ (nat_lit 24)) ec45655_1316_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ ec45655_1316_1_261 p u l i ec45655_1316_1_228 Bool.false (nat_lit 24) (ec45655_1316_1_300 p u l i hi)

private theorem ec45655_1316_1_302 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) → ∀ (l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_217 ec45655_1316_1_233) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (hu' : @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (l : Real) (i : Nat) ↦ ec45655_1316_1_260 p u l i ec45655_1316_1_217 ec45655_1316_1_233 Bool.false Bool.true (ec45655_1316_1_261 p u l i ec45655_1316_1_214 Bool.false (nat_lit 49) (ec45655_1316_1_265 p u l i (ec45655_1316_1_45 p) (ec45655_1316_1_49 p) ec45655_1316_1_171 ec45655_1316_1_163 (ec45655_1316_1_254 p u l i ec45655_1316_1_99 (ec45655_1316_1_45 p) (ec45655_1316_1_243 p u l i) (ec45655_1316_1_275 p u l i)) (ec45655_1316_1_258 p u l i ec45655_1316_1_90 (ec45655_1316_1_49 p) (ec45655_1316_1_235 u l i) (ec45655_1316_1_276 p u l i)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec45655_1316_1_22 p) (ec45655_1316_1_32 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m_upper p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero u (ec45655_1316_1_22 p) hu hu')))) (ec45655_1316_1_296 p u l i)

private theorem ec45655_1316_1_303 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) → ∀ (l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) ec45655_1316_1_251 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_245 ec45655_1316_1_251) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (hu' : @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (l : Real) (i : Nat) ↦ ec45655_1316_1_260 p u l i ec45655_1316_1_245 ec45655_1316_1_251 Bool.true Bool.false (ec45655_1316_1_302 p u hu hu' l i)

private theorem ec45655_1316_1_304 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) → ∀ (l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_211 ec45655_1316_1_241) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (hu' : @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (l : Real) (i : Nat) ↦ ec45655_1316_1_287 p u l i (ec45655_1316_1_299 p u hu hu' l i)

private theorem ec45655_1316_1_305 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) → ∀ (l : Real) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) ec45655_1316_1_264 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_247 ec45655_1316_1_264) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (hu' : @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (l : Real) (i : Nat) ↦ ec45655_1316_1_260 p u l i ec45655_1316_1_247 ec45655_1316_1_264 Bool.false Bool.true (ec45655_1316_1_304 p u hu hu' l i)

private theorem ec45655_1316_1_306 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_207 ec45655_1316_1_230) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ ec45655_1316_1_297 p u l i hi (ec45655_1316_1_301 p u l i hi)

private theorem ec45655_1316_1_307 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) ec45655_1316_1_238 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add ec45655_1316_1_242 ec45655_1316_1_238) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) ↦ ec45655_1316_1_260 p u l i ec45655_1316_1_242 ec45655_1316_1_238 Bool.false Bool.true (ec45655_1316_1_306 p u l i hi)

private theorem ec45655_1316_1_308 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_261 p u l i

private theorem ec45655_1316_1_309 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i k l_1 : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) l_1 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add k l_1) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_260 p u l i

private theorem ec45655_1316_1_310 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Nat), Not (@LT.lt Nat instLTNat i (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Nat) (h : Not (@LT.lt Nat instLTNat i (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLt i (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) h

private theorem ec45655_1316_1_311 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_255 p u l i

private theorem ec45655_1316_1_313 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_1316_1_124 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_254 p u l i

private theorem ec45655_1316_1_314 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_1316_1_256 p u l i) y l_1 → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_1316_1_256 p u l i) (Nat.add k l_1) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_265 p u l i

private theorem ec45655_1316_1_315 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_124 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_258 p u l i

private theorem ec45655_1316_1_316 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u → @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) → ∀ (l : Real), @LE.le Real Real.instLE l u → ∀ (i : Nat), @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u) → Not (@LT.lt Nat instLTNat i (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (hu : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) u) (hu' : @LE.le Real Real.instLE u (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (l : Real) (hl' : @LE.le Real Real.instLE l u) (i : Nat) (hi : @LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) i) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u)) (h : Not (@LT.lt Nat instLTNat i (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i) (Nat.add ec45655_1316_1_267 ec45655_1316_1_268) (ec45655_1316_1_309 p u l i ec45655_1316_1_267 ec45655_1316_1_268 Bool.true Bool.true (ec45655_1316_1_303 p u hu hu' l i (ec45655_1316_1_309 p u l i ec45655_1316_1_225 ec45655_1316_1_239 Bool.false Bool.false (ec45655_1316_1_308 p u l i ec45655_1316_1_224 Bool.false (nat_lit 18) (ec45655_1316_1_314 p u l i (ec45655_1316_1_27 p) (ec45655_1316_1_17 p) ec45655_1316_1_180 ec45655_1316_1_183 (ec45655_1316_1_313 p u l i ec45655_1316_1_107 (ec45655_1316_1_27 p) (ec45655_1316_1_246 p u l i) (ec45655_1316_1_273 p u l i)) (ec45655_1316_1_272 p u l i) (ec45655_1316_1_43 p))) (ec45655_1316_1_309 p u l i ec45655_1316_1_227 ec45655_1316_1_206 Bool.false Bool.false (ec45655_1316_1_308 p u l i ec45655_1316_1_226 Bool.false (nat_lit 68) (ec45655_1316_1_314 p u l i (ec45655_1316_1_17 p) (ec45655_1316_1_14 i) ec45655_1316_1_182 ec45655_1316_1_187 (ec45655_1316_1_313 p u l i ec45655_1316_1_110 (ec45655_1316_1_17 p) (ec45655_1316_1_250 p u l i) (ec45655_1316_1_269 p u l i)) (ec45655_1316_1_315 p u l i ec45655_1316_1_116 (ec45655_1316_1_14 i) (ec45655_1316_1_312 p u l i) (ec45655_1316_1_311 p u l i)) (ec45655_1316_1_310 p i h))) (ec45655_1316_1_293 p u l i)))) (ec45655_1316_1_305 p u hu hu' l i (ec45655_1316_1_307 p u l i hi (ec45655_1316_1_289 p u hu l hl' i hi (ec45655_1316_1_259 p u l i (ec45655_1316_1_29 i) (ec45655_1316_1_153 i) ec45655_1316_1_188 ec45655_1316_1_151 (ec45655_1316_1_262 p u l i (ec45655_1316_1_14 i) ec45655_1316_1_186 (nat_lit 69) (ec45655_1316_1_313 p u l i ec45655_1316_1_116 (ec45655_1316_1_14 i) (ec45655_1316_1_312 p u l i) (ec45655_1316_1_311 p u l i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec45655_1316_1_256 p u l i) (ec45655_1316_1_148 i) ec45655_1316_1_142 (nat_lit 25) (ec45655_1316_1_315 p u l i ec45655_1316_1_18 (ec45655_1316_1_148 i) (ec45655_1316_1_189 i) (ec45655_1316_1_281 p u l i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLt (ec45655_1316_1_14 i) ec45655_1316_1_56 ec45655_1316_1_115 (ec45655_1316_1_29 i) (ec45655_1316_1_153 i) (ec45655_1316_1_24 i (nat_lit 69) ec45655_1316_1_35 (ec45655_1316_1_14 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec45655_1316_1_103 i) (ec45655_1316_1_14 i) (ec45655_1316_1_103 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec45655_1316_1_14 i) ec45655_1316_1_35 (ec45655_1316_1_103 i) ec45655_1316_1_35 (ec45655_1316_1_103 i) (ec45655_1316_1_25 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec45655_1316_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec45655_1316_1_103 i))) (ec45655_1316_1_25 i))) (ec45655_1316_1_24 i (nat_lit 25) ec45655_1316_1_112 (ec45655_1316_1_148 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec45655_1316_1_148 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_1316_1_17 p) (ec45655_1316_1_14 i) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_1316_1_27 p) (ec45655_1316_1_17 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_1316_1_51 (ec45655_1316_1_27 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119 (Nat.add ec45655_1316_1_89 ec45655_1316_1_105) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_1316_1_51 (nat_lit 0) (ec45655_1316_1_36 ec45655_1316_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec45655_1316_1_141) (ec45655_1316_1_140 ec45655_1316_1_5 ec45655_1316_1_51 ec45655_1316_1_85 ec45655_1316_1_144) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec45655_1316_1_141 ec45655_1316_1_89 ec45655_1316_1_105 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec45655_1316_1_141 ec45655_1316_1_58 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec45655_1316_1_141 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_1316_1_35 (nat_lit 0) ec45655_1316_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec45655_1316_1_141) (ec45655_1316_1_145 (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec45655_1316_1_216) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec45655_1316_1_141 ec45655_1316_1_48 ec45655_1316_1_51 ec45655_1316_1_67 ec45655_1316_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec45655_1316_1_141 ec45655_1316_1_35 ec45655_1316_1_46 (nat_lit 1000000) (ec45655_1316_1_140 (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec45655_1316_1_216)) (ec45655_1316_1_145 ec45655_1316_1_5 ec45655_1316_1_51 ec45655_1316_1_85 ec45655_1316_1_144) ec45655_1316_1_118))) (ec45655_1316_1_70 p)) (ec45655_1316_1_43 p)) (ec45655_1316_1_310 p i h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184 (Nat.add ec45655_1316_1_130 ec45655_1316_1_133) ec45655_1316_1_56 ec45655_1316_1_115 (Nat.mul (nat_lit 69) ec45655_1316_1_61) (Nat.mul (nat_lit 25) ec45655_1316_1_86) (ec45655_1316_1_203 ec45655_1316_1_35 ec45655_1316_1_61 (nat_lit 69) (ec45655_1316_1_190 (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 476)) ec45655_1316_1_248)) (ec45655_1316_1_201 ec45655_1316_1_112 ec45655_1316_1_86 (nat_lit 25) (ec45655_1316_1_191 ec45655_1316_1_6 ec45655_1316_1_112 ec45655_1316_1_83 ec45655_1316_1_237)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec45655_1316_1_193 ec45655_1316_1_130 ec45655_1316_1_133 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec45655_1316_1_193 ec45655_1316_1_56 ec45655_1316_1_33 ec45655_1316_1_79 ec45655_1316_1_100 (ec45655_1316_1_201 ec45655_1316_1_35 ec45655_1316_1_62 (nat_lit 69) (ec45655_1316_1_191 (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 476)) ec45655_1316_1_248)) (ec45655_1316_1_203 ec45655_1316_1_16 ec45655_1316_1_95 (nat_lit 25) (ec45655_1316_1_190 ec45655_1316_1_19 ec45655_1316_1_16 ec45655_1316_1_160 ec45655_1316_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146 (Nat.add ec45655_1316_1_138 ec45655_1316_1_139) ec45655_1316_1_56 ec45655_1316_1_33 (Nat.mul (nat_lit 69) ec45655_1316_1_68) (Nat.mul (nat_lit 25) ec45655_1316_1_81) (ec45655_1316_1_169 ec45655_1316_1_35 ec45655_1316_1_68 (nat_lit 69) (ec45655_1316_1_165 (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3104)) ec45655_1316_1_240)) (ec45655_1316_1_170 ec45655_1316_1_16 ec45655_1316_1_81 (nat_lit 25) (ec45655_1316_1_164 ec45655_1316_1_4 ec45655_1316_1_16 ec45655_1316_1_71 ec45655_1316_1_229)) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec45655_1316_1_168 ec45655_1316_1_138 ec45655_1316_1_139 Bool.true Bool.false (ec45655_1316_1_173 ec45655_1316_1_128 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec45655_1316_1_168 ec45655_1316_1_56 ec45655_1316_1_34 ec45655_1316_1_82 ec45655_1316_1_102 (ec45655_1316_1_170 ec45655_1316_1_35 ec45655_1316_1_65 (nat_lit 69) (ec45655_1316_1_164 (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3104)) ec45655_1316_1_240)) (ec45655_1316_1_169 ec45655_1316_1_13 ec45655_1316_1_91 (nat_lit 100) (ec45655_1316_1_165 ec45655_1316_1_23 ec45655_1316_1_13 ec45655_1316_1_109 ec45655_1316_1_166)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185 (Nat.add ec45655_1316_1_123 ec45655_1316_1_132) ec45655_1316_1_56 ec45655_1316_1_34 (Nat.mul (nat_lit 69) ec45655_1316_1_60) (Nat.mul (nat_lit 100) ec45655_1316_1_93) (ec45655_1316_1_202 ec45655_1316_1_35 ec45655_1316_1_60 (nat_lit 69) (ec45655_1316_1_195 (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec45655_1316_1_249)) (ec45655_1316_1_200 ec45655_1316_1_13 ec45655_1316_1_93 (nat_lit 100) (ec45655_1316_1_199 ec45655_1316_1_20 ec45655_1316_1_13 ec45655_1316_1_159 ec45655_1316_1_192)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec45655_1316_1_194 ec45655_1316_1_123 ec45655_1316_1_132 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec45655_1316_1_194 ec45655_1316_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec45655_1316_1_111) ec45655_1316_1_80 ec45655_1316_1_94 (ec45655_1316_1_200 ec45655_1316_1_35 ec45655_1316_1_63 (nat_lit 69) (ec45655_1316_1_199 (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec45655_1316_1_249)) (ec45655_1316_1_202 ec45655_1316_1_111 ec45655_1316_1_87 (nat_lit 100) (ec45655_1316_1_195 ec45655_1316_1_12 ec45655_1316_1_111 ec45655_1316_1_74 ec45655_1316_1_236)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec45655_1316_1_194 ec45655_1316_1_121 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec45655_1316_1_194 ec45655_1316_1_111 ec45655_1316_1_13 ec45655_1316_1_77 ec45655_1316_1_96 (ec45655_1316_1_199 ec45655_1316_1_12 ec45655_1316_1_111 ec45655_1316_1_74 ec45655_1316_1_236) (ec45655_1316_1_195 ec45655_1316_1_20 ec45655_1316_1_13 ec45655_1316_1_159 ec45655_1316_1_192) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec45655_1316_1_173 ec45655_1316_1_131 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec45655_1316_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec45655_1316_1_13) ec45655_1316_1_16 ec45655_1316_1_101 ec45655_1316_1_73 (ec45655_1316_1_170 ec45655_1316_1_13 ec45655_1316_1_97 (nat_lit 4) (ec45655_1316_1_164 ec45655_1316_1_23 ec45655_1316_1_13 ec45655_1316_1_109 ec45655_1316_1_166)) (ec45655_1316_1_165 ec45655_1316_1_4 ec45655_1316_1_16 ec45655_1316_1_71 ec45655_1316_1_229) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 16) (nat_lit 4) (nat_lit 2) ((by decide +kernel)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec45655_1316_1_193 ec45655_1316_1_122 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec45655_1316_1_193 ec45655_1316_1_16 ec45655_1316_1_112 ec45655_1316_1_92 ec45655_1316_1_75 (ec45655_1316_1_191 ec45655_1316_1_19 ec45655_1316_1_16 ec45655_1316_1_160 ec45655_1316_1_197) (ec45655_1316_1_190 ec45655_1316_1_6 ec45655_1316_1_112 ec45655_1316_1_83 ec45655_1316_1_237) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec45655_1316_1_108 Bool.false (nat_lit 16) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16))))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem exists_chunk {u : ℝ} (hu : 0 < u) (hu' : u ≤ p.m) {l : ℝ}
    (hl : 1 / u ≤ l) (hl' : l ≤ u) :
    ∃ i : Fin p.B, chunkStart p u i ≤ l ∧ l < 16 * chunkStart p u i := by
  obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near ((div_le_iff₀ hu).mp hl)
    (by norm_num : (1 : ℝ) < 16)
  have bound : i < p.B := by
    exact (@Classical.byContradiction (@LT.lt Nat instLTNat i (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (ec45655_1316_1_316 p u hu hu' l hl' i hi))
  refine ⟨⟨i, bound⟩, (div_le_iff₀ hu).mpr hi, ?_⟩
  unfold chunkStart
  rw [← mul_div_assoc]
  exact (lt_div_iff₀ hu).mpr (by simpa only [pow_succ'] using hi')

private theorem ec45655_2140_1_13 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.true (nat_lit 4)

private theorem ec45655_2140_1_14 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 8) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.true (nat_lit 8)

private theorem ec45655_2140_1_27 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2

private theorem ec45655_2140_1_28 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec45655_2140_1_27 p).2

private theorem ec45655_2140_1_31 :
    ∀ (l s : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) l → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l s)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) l → @LT.lt Real Real.instLT s (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT l (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) s → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT l (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT s (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l s)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) l → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) s → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l s)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) l → @LE.le Real Real.instLE s (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE l (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) s → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE l (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE s (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l s)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) l → @LE.le Real Real.instLE l (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) s → @LE.le Real Real.instLE s (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l s) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true l) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true s))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true l) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true s))))))))))))) :=
  fun (l s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true l s

private theorem ec45655_2140_1_78 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec45655_2140_1_62 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_62 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec45655_2140_1_62 p)

private theorem ec45655_2140_1_80 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec45655_2140_1_60) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec45655_2140_1_60 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec45655_2140_1_60

private theorem ec45655_2140_1_89 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec45655_2140_1_49) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2140_1_49 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2140_1_49 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20) ec45655_2140_1_49 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2140_1_49 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec45655_2140_1_49

private theorem ec45655_2140_1_92 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec45655_2140_1_49), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 s ec45655_2140_1_49 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec45655_2140_1_49

private theorem ec45655_2140_1_94 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec45655_2140_1_49) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec45655_2140_1_49

private theorem ec45655_2140_1_107 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec45655_2140_1_63) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec45655_2140_1_63 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec45655_2140_1_63 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 44) ec45655_2140_1_63 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec45655_2140_1_63 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec45655_2140_1_63

private theorem ec45655_2140_1_114 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec45655_2140_1_49) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2140_1_49 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec45655_2140_1_49

private theorem ec45655_2140_1_116 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec45655_2140_1_63) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec45655_2140_1_63 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec45655_2140_1_63 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec45655_2140_1_63

private theorem ec45655_2140_1_117 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec45655_2140_1_63) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec45655_2140_1_63 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec45655_2140_1_63 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_63 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec45655_2140_1_63

private theorem ec45655_2140_1_119 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec45655_2140_1_63), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec45655_2140_1_63 s ec45655_2140_1_63 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec45655_2140_1_63

private theorem ec45655_2140_1_121 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec45655_2140_1_63) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec45655_2140_1_63 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec45655_2140_1_63 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_63 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec45655_2140_1_63

private theorem ec45655_2140_1_122 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec45655_2140_1_49) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2140_1_49 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec45655_2140_1_49

private theorem ec45655_2140_1_125 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 8) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 8) (nat_lit 3) (nat_lit 2) ((by decide +kernel))

private theorem ec45655_2140_1_126 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel))

private theorem ec45655_2140_1_129 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec45655_2140_1_61 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec45655_2140_1_61) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec45655_2140_1_61 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

private theorem ec45655_2140_1_131 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec45655_2140_1_50)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ec45655_2140_1_50) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec45655_2140_1_50

private theorem ec45655_2140_1_132 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec45655_2140_1_133 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel))

private theorem ec45655_2140_1_143 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec45655_2140_1_137 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec45655_2140_1_137 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec45655_2140_1_137

private theorem ec45655_2140_1_164 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_59 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_59 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_59 p) → @LT.lt Real Real.instLT (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_59 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2140_1_59 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_59 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2140_1_59 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_59 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_59 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_59 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_59 p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_59 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2140_1_59 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_59 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2140_1_59 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_59 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_59 p) → @LE.le Real Real.instLE (ec45655_2140_1_59 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_59 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_59 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_59 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_59 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_59 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_59 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_59 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_59 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec45655_2140_1_59 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

private theorem ec45655_2140_1_171 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec45655_2140_1_60) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec45655_2140_1_60 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec45655_2140_1_192 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel))

private theorem ec45655_2140_1_197 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec45655_2140_1_203 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec45655_2140_1_220 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_62 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec45655_2140_1_62 p) ec45655_2140_1_50)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec45655_2140_1_62 p) ec45655_2140_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec45655_2140_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_62 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_62 p) → @LE.le Real Real.instLE (ec45655_2140_1_62 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec45655_2140_1_62 p) ec45655_2140_1_50) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec45655_2140_1_62 p) ec45655_2140_1_50 ((by decide +kernel))).2

private theorem ec45655_2140_1_222 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec45655_2140_1_212 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec45655_2140_1_212 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec45655_2140_1_212 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

private theorem ec45655_2140_1_230 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec45655_2140_1_224 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_224 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec45655_2140_1_224 p)

private theorem ec45655_2140_1_232 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec45655_2140_1_136) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec45655_2140_1_136 Bool.false (nat_lit 1000000) (nat_lit 1) ec45655_2140_1_80

private theorem ec45655_2140_1_245 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec45655_2140_1_137 (ec45655_2140_1_53 p)) (ec45655_2140_1_53 p) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_143 (ec45655_2140_1_53 p) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec45655_2140_1_264 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec45655_2140_1_127 (ec45655_2140_1_59 p)) (ec45655_2140_1_59 p) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec45655_2140_1_127 (ec45655_2140_1_59 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec45655_2140_1_61)

private theorem ec45655_2140_1_275 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_213 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec45655_2140_1_213 p) ec45655_2140_1_52)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec45655_2140_1_213 p) ec45655_2140_1_52)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec45655_2140_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_213 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_213 p) → @LE.le Real Real.instLE (ec45655_2140_1_213 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec45655_2140_1_213 p) ec45655_2140_1_52) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec45655_2140_1_213 p) ec45655_2140_1_52 ((by decide +kernel))).2

private theorem ec45655_2140_1_284 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec45655_2140_1_235 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec45655_2140_1_235 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec45655_2140_1_27 p).1

private theorem ec45655_2140_1_288 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_62 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_250 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_62 p) (ec45655_2140_1_250 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_62 p) → @LT.lt Real Real.instLT (ec45655_2140_1_250 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_62 p) (ec45655_2140_1_250 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2140_1_62 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_250 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_62 p) (ec45655_2140_1_250 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2140_1_62 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec45655_2140_1_250 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_62 p) (ec45655_2140_1_250 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_62 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_250 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_62 p) (ec45655_2140_1_250 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_62 p) → @LE.le Real Real.instLE (ec45655_2140_1_250 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_62 p) (ec45655_2140_1_250 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2140_1_62 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_250 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_62 p) (ec45655_2140_1_250 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2140_1_62 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec45655_2140_1_250 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_62 p) (ec45655_2140_1_250 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_62 p) → @LE.le Real Real.instLE (ec45655_2140_1_62 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_62 p) (ec45655_2140_1_250 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_250 p) → @LE.le Real Real.instLE (ec45655_2140_1_250 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_62 p) (ec45655_2140_1_250 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_62 p) (ec45655_2140_1_250 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_62 p) (ec45655_2140_1_250 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_62 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_250 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_62 p) (ec45655_2140_1_250 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_62 p) (ec45655_2140_1_250 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_62 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_250 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec45655_2140_1_62 p) (ec45655_2140_1_250 p)

private theorem ec45655_2140_1_291 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec45655_2140_1_242 (ec45655_2140_1_43 p u i)) (ec45655_2140_1_43 p u i) Bool.false (nat_lit 16) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec45655_2140_1_242 (ec45655_2140_1_43 p u i) Bool.false (nat_lit 16) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16))

private theorem ec45655_2140_1_297 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec45655_2140_1_240 (ec45655_2140_1_53 p)) (ec45655_2140_1_53 p) Bool.false (nat_lit 1000) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec45655_2140_1_240 (ec45655_2140_1_53 p) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

private theorem ec45655_2140_1_303 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_56 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273

private theorem ec45655_2140_1_305 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273 ec45655_2140_1_56 ec45655_2140_1_273 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273

private theorem ec45655_2140_1_307 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_56 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273

private theorem ec45655_2140_1_313 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec45655_2140_1_255) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec45655_2140_1_81)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec45655_2140_1_255 ec45655_2140_1_81 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec45655_2140_1_325 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_308 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_308 p) → @LT.lt Real Real.instLT s (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2140_1_308 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) s → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2140_1_308 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT s (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_308 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) s → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_308 p) → @LE.le Real Real.instLE s (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2140_1_308 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) s → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2140_1_308 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE s (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_308 p) → @LE.le Real Real.instLE (ec45655_2140_1_308 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) s → @LE.le Real Real.instLE s (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_308 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true s))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_308 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true s))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec45655_2140_1_308 p) s

private theorem ec45655_2140_1_333 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_308 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) s → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_308 p) → @LE.le Real Real.instLE s (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2140_1_308 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) s → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2140_1_308 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE s (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_308 p) → @LE.le Real Real.instLE (ec45655_2140_1_308 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) s → @LE.le Real Real.instLE s (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_308 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true s))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_308 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true s))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ (ec45655_2140_1_325 p s).2.2.2.2

private theorem ec45655_2140_1_357 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_330 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_49 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_114 (ec45655_2140_1_330 p)

private theorem ec45655_2140_1_358 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec45655_2140_1_63 (ec45655_2140_1_327 p) ec45655_2140_1_63 (ec45655_2140_1_327 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_119 (ec45655_2140_1_327 p)

private theorem ec45655_2140_1_359 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec45655_2140_1_63 (ec45655_2140_1_327 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec45655_2140_1_63 (ec45655_2140_1_327 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_63 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_121 (ec45655_2140_1_327 p)

private theorem ec45655_2140_1_360 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_330 p) ec45655_2140_1_49 (ec45655_2140_1_330 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_92 (ec45655_2140_1_330 p)

private theorem ec45655_2140_1_361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_330 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_49 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_122 (ec45655_2140_1_330 p)

private theorem ec45655_2140_1_363 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec45655_2140_1_63 (ec45655_2140_1_327 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec45655_2140_1_63 (ec45655_2140_1_327 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_63 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_117 (ec45655_2140_1_327 p)

private theorem ec45655_2140_1_367 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_356 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec45655_2140_1_356 p)

private theorem ec45655_2140_1_368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_356 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec45655_2140_1_356 p)

private theorem ec45655_2140_1_387 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_249 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_285 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_249 p) → @LT.lt Real Real.instLT (ec45655_2140_1_285 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2140_1_249 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_285 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2140_1_249 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec45655_2140_1_285 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_249 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_285 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_249 p) → @LE.le Real Real.instLE (ec45655_2140_1_285 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2140_1_249 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_285 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2140_1_249 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec45655_2140_1_285 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_249 p) → @LE.le Real Real.instLE (ec45655_2140_1_249 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_285 p) → @LE.le Real Real.instLE (ec45655_2140_1_285 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_285 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_285 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)

private theorem ec45655_2140_1_392 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_249 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_285 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_249 p) → @LE.le Real Real.instLE (ec45655_2140_1_285 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2140_1_249 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_285 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2140_1_249 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec45655_2140_1_285 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_249 p) → @LE.le Real Real.instLE (ec45655_2140_1_249 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_285 p) → @LE.le Real Real.instLE (ec45655_2140_1_285 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_285 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_285 p)))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec45655_2140_1_387 p).2.2.2.2

private theorem ec45655_2140_1_400 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_356 p) ec45655_2140_1_149 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_356 p) (Nat.mul (Nat.succ n) ec45655_2140_1_149) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec45655_2140_1_356 p) ec45655_2140_1_149

private theorem ec45655_2140_1_407 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec45655_2140_1_47 (ec45655_2140_1_379 p) ec45655_2140_1_47 (ec45655_2140_1_379 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4004) ec45655_2140_1_47 (ec45655_2140_1_379 p)

private theorem ec45655_2140_1_409 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec45655_2140_1_47 (ec45655_2140_1_379 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec45655_2140_1_47 (ec45655_2140_1_379 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_47 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4004) ec45655_2140_1_47 (ec45655_2140_1_379 p)

private theorem ec45655_2140_1_410 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec45655_2140_1_47 (ec45655_2140_1_379 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec45655_2140_1_47 (ec45655_2140_1_379 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_47 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4004) ec45655_2140_1_47 (ec45655_2140_1_379 p)

private theorem ec45655_2140_1_417 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec45655_2140_1_411 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_411 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_411 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec45655_2140_1_411 p))) (And (@LT.lt Real Real.instLT (ec45655_2140_1_411 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec45655_2140_1_411 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_411 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec45655_2140_1_411 p))) (@LE.le Real Real.instLE (ec45655_2140_1_411 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec45655_2140_1_411 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec45655_2140_1_411 p)

private theorem ec45655_2140_1_421 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_411 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec45655_2140_1_411 p))) (And (@LT.lt Real Real.instLT (ec45655_2140_1_411 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec45655_2140_1_411 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_411 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec45655_2140_1_411 p))) (@LE.le Real Real.instLE (ec45655_2140_1_411 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec45655_2140_1_411 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec45655_2140_1_417 p).2

private theorem ec45655_2140_1_422 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec45655_2140_1_411 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_411 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec45655_2140_1_417 p).1

private theorem ec45655_2140_1_436 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132) ec45655_2140_1_112 (ec45655_2140_1_401 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132) ec45655_2140_1_112 (ec45655_2140_1_401 p u l i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_112 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 132) ec45655_2140_1_112 (ec45655_2140_1_401 p u l i)

private theorem ec45655_2140_1_440 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132) ec45655_2140_1_112 (ec45655_2140_1_401 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132) ec45655_2140_1_112 (ec45655_2140_1_401 p u l i) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 132) ec45655_2140_1_112 (ec45655_2140_1_401 p u l i)

private theorem ec45655_2140_1_441 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_118 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i)

private theorem ec45655_2140_1_442 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i)

private theorem ec45655_2140_1_444 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_118 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i)

private theorem ec45655_2140_1_447 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132) ec45655_2140_1_112 (ec45655_2140_1_401 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132) ec45655_2140_1_112 (ec45655_2140_1_401 p u l i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_112 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 132) ec45655_2140_1_112 (ec45655_2140_1_401 p u l i)

private theorem ec45655_2140_1_448 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132) ec45655_2140_1_112 (ec45655_2140_1_401 p u l i) ec45655_2140_1_112 (ec45655_2140_1_401 p u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 132) ec45655_2140_1_112 (ec45655_2140_1_401 p u l i)

private theorem ec45655_2140_1_449 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i)

private theorem ec45655_2140_1_450 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (k l_1 : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_438 p u l i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_438 p u l i) l_1 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_438 p u l i) (Nat.add k l_1) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec45655_2140_1_438 p u l i)

private theorem ec45655_2140_1_451 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (k l_1 : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_437 p u l i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_437 p u l i) l_1 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_437 p u l i) (Nat.add k l_1) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec45655_2140_1_437 p u l i)

private theorem ec45655_2140_1_458 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec45655_2140_1_300 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 16) (ec45655_2140_1_43 p u i))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec45655_2140_1_300 p u i) (ec45655_2140_1_43 p u i) Bool.false (nat_lit 16) (nat_lit 0) (ec45655_2140_1_291 p u i)

private theorem ec45655_2140_1_477 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_285 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_295 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec45655_2140_1_285 p) (ec45655_2140_1_295 p) (ec45655_2140_1_222 p)

private theorem ec45655_2140_1_481 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_43 p u i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_459 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_43 p u i) → @LT.lt Real Real.instLT (ec45655_2140_1_459 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2140_1_43 p u i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_459 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec45655_2140_1_43 p u i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec45655_2140_1_459 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_43 p u i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_459 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_43 p u i) → @LE.le Real Real.instLE (ec45655_2140_1_459 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2140_1_43 p u i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_459 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec45655_2140_1_43 p u i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec45655_2140_1_459 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_43 p u i) → @LE.le Real Real.instLE (ec45655_2140_1_43 p u i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec45655_2140_1_459 p) → @LE.le Real Real.instLE (ec45655_2140_1_459 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_43 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_459 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_43 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_459 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)

private theorem ec45655_2140_1_483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_356 p) ec45655_2140_1_201 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_356 p) ec45655_2140_1_243 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_356 p) (Nat.add ec45655_2140_1_201 ec45655_2140_1_243) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec45655_2140_1_356 p) ec45655_2140_1_201 ec45655_2140_1_243

private theorem ec45655_2140_1_516 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273 ec45655_2140_1_4 ec45655_2140_1_173 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273 ec45655_2140_1_4 ec45655_2140_1_136 ec45655_2140_1_173 ec45655_2140_1_305

private theorem ec45655_2140_1_568 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_62 p) ec45655_2140_1_81) (ec45655_2140_1_298 p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_62 p) (ec45655_2140_1_298 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec45655_2140_1_62 p) ec45655_2140_1_81 (ec45655_2140_1_298 p) (ec45655_2140_1_298 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec45655_2140_1_298 p))

private theorem ec45655_2140_1_614 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_330 p) ec45655_2140_1_21 (ec45655_2140_1_281 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_94 (ec45655_2140_1_330 p) ec45655_2140_1_21 (ec45655_2140_1_59 p) (ec45655_2140_1_281 p) (ec45655_2140_1_360 p)

private theorem ec45655_2140_1_615 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec45655_2140_1_63 (ec45655_2140_1_327 p) ec45655_2140_1_15 (ec45655_2140_1_170 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_116 (ec45655_2140_1_327 p) ec45655_2140_1_15 (ec45655_2140_1_249 p) (ec45655_2140_1_170 p) (ec45655_2140_1_358 p)

private theorem ec45655_2140_1_616 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec45655_2140_1_63 (ec45655_2140_1_327 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_63 ec45655_2140_1_15) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_363 p ec45655_2140_1_15 (ec45655_2140_1_249 p) (ec45655_2140_1_170 p) (ec45655_2140_1_358 p)

private theorem ec45655_2140_1_625 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_459 p) ec45655_2140_1_262) (ec45655_2140_1_459 p) Bool.false (nat_lit 1) (nat_lit 4) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec45655_2140_1_459 p) ec45655_2140_1_262 Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec45655_2140_1_247 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))

private theorem ec45655_2140_1_655 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_498 p u i) ec45655_2140_1_259) (ec45655_2140_1_498 p u i) Bool.false (nat_lit 1) (nat_lit 8) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec45655_2140_1_498 p u i) ec45655_2140_1_259 Bool.false (nat_lit 1) (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec45655_2140_1_237 Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 8)))

private theorem ec45655_2140_1_688 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec45655_2140_1_47 (ec45655_2140_1_379 p) ec45655_2140_1_25 (ec45655_2140_1_169 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4004) ec45655_2140_1_47 (ec45655_2140_1_379 p) ec45655_2140_1_25 (ec45655_2140_1_311 p) (ec45655_2140_1_169 p) (ec45655_2140_1_407 p)

private theorem ec45655_2140_1_703 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec45655_2140_1_63 (ec45655_2140_1_327 p)) (ec45655_2140_1_53 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_63 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_359 p (nat_lit 1) (ec45655_2140_1_53 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec45655_2140_1_615 p)

private theorem ec45655_2140_1_707 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i) ec45655_2140_1_45 (ec45655_2140_1_214 p u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2140_1_449 p u l i ec45655_2140_1_45 (ec45655_2140_1_300 p u i) (ec45655_2140_1_214 p u l i) (ec45655_2140_1_442 p u l i)

private theorem ec45655_2140_1_708 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132) ec45655_2140_1_112 (ec45655_2140_1_401 p u l i) ec45655_2140_1_57 (ec45655_2140_1_216 p u l i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2140_1_440 p u l i ec45655_2140_1_57 (ec45655_2140_1_300 p u i) (ec45655_2140_1_216 p u l i) (ec45655_2140_1_448 p u l i)

private theorem ec45655_2140_1_713 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_710 p) ec45655_2140_1_49 (ec45655_2140_1_710 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_92 (ec45655_2140_1_710 p)

private theorem ec45655_2140_1_715 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_710 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_710 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_49 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_122 (ec45655_2140_1_710 p)

private theorem ec45655_2140_1_717 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_710 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_710 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_49 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_114 (ec45655_2140_1_710 p)

private theorem ec45655_2140_1_718 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_714 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec45655_2140_1_714 p)

private theorem ec45655_2140_1_719 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_714 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec45655_2140_1_714 p)

private theorem ec45655_2140_1_731 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec45655_2140_1_464 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec45655_2140_1_424 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec45655_2140_1_464 p) (ec45655_2140_1_424 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec45655_2140_1_81 (ec45655_2140_1_424 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec45655_2140_1_762 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_714 p) ec45655_2140_1_157 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_714 p) ec45655_2140_1_238 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_714 p) (Nat.add ec45655_2140_1_157 ec45655_2140_1_238) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec45655_2140_1_714 p) ec45655_2140_1_157 ec45655_2140_1_238

private theorem ec45655_2140_1_792 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_224 p) (ec45655_2140_1_62 p)) (ec45655_2140_1_362 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec45655_2140_1_224 p) (ec45655_2140_1_62 p) (ec45655_2140_1_298 p) (ec45655_2140_1_228 p) (ec45655_2140_1_362 p) (ec45655_2140_1_230 p) (ec45655_2140_1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec45655_2140_1_62 p) (ec45655_2140_1_298 p) ec45655_2140_1_81 (ec45655_2140_1_298 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec45655_2140_1_298 p)))

private theorem ec45655_2140_1_798 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 132) ec45655_2140_1_112 (ec45655_2140_1_401 p u l i) ec45655_2140_1_1 (ec45655_2140_1_155 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2140_1_440 p u l i ec45655_2140_1_1 l (ec45655_2140_1_155 p u i) (ec45655_2140_1_708 p u l i)

private theorem ec45655_2140_1_799 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132) ec45655_2140_1_112 (ec45655_2140_1_401 p u l i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg l) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_112 ec45655_2140_1_1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2140_1_436 p u l i ec45655_2140_1_1 l (ec45655_2140_1_155 p u i) (ec45655_2140_1_708 p u l i)

private theorem ec45655_2140_1_800 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i) ec45655_2140_1_19 (ec45655_2140_1_142 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2140_1_449 p u l i ec45655_2140_1_19 l (ec45655_2140_1_142 p u i) (ec45655_2140_1_707 p u l i)

private theorem ec45655_2140_1_846 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_43 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_118 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2140_1_444 p u l i (nat_lit 1) (ec45655_2140_1_43 p u i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72)) (ec45655_2140_1_800 p u l i)

private theorem ec45655_2140_1_854 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec45655_2140_1_424 p) (ec45655_2140_1_464 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec45655_2140_1_464 p) (ec45655_2140_1_424 p) (ec45655_2140_1_731 p)

private theorem ec45655_2140_1_855 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_464 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_424 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec45655_2140_1_464 p) (ec45655_2140_1_424 p) (ec45655_2140_1_731 p)

private theorem ec45655_2140_1_910 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_356 p) (Nat.add ec45655_2140_1_166 ec45655_2140_1_148) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec45655_2140_1_356 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec45655_2140_1_53 p)) (ec45655_2140_1_249 p) ec45655_2140_1_166 ec45655_2140_1_148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec45655_2140_1_356 p) (ec45655_2140_1_53 p) ec45655_2140_1_108 (nat_lit 10) (ec45655_2140_1_363 p (nat_lit 1) (ec45655_2140_1_53 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec45655_2140_1_615 p))) (ec45655_2140_1_359 p ec45655_2140_1_15 (ec45655_2140_1_249 p) (ec45655_2140_1_170 p) (ec45655_2140_1_358 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec45655_2140_1_249 p) (ec45655_2140_1_53 p) Bool.false (nat_lit 10) (nat_lit 0) (ec45655_2140_1_245 p))

private theorem ec45655_2140_1_922 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_710 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_49 ec45655_2140_1_21) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_717 p ec45655_2140_1_21 (ec45655_2140_1_554 p) (ec45655_2140_1_479 p) (ec45655_2140_1_713 p)

private theorem ec45655_2140_1_923 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_710 p) ec45655_2140_1_21 (ec45655_2140_1_479 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_94 (ec45655_2140_1_710 p) ec45655_2140_1_21 (ec45655_2140_1_554 p) (ec45655_2140_1_479 p) (ec45655_2140_1_713 p)

private theorem ec45655_2140_1_948 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_309 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)

private theorem ec45655_2140_1_949 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)

private theorem ec45655_2140_1_950 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_309 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)

private theorem ec45655_2140_1_952 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)

private theorem ec45655_2140_1_953 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l_1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec45655_2140_1_951 p u l i s)

private theorem ec45655_2140_1_954 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) (k l_1 : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) l_1 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add k l_1) (Bool.or s_1 t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec45655_2140_1_951 p u l i s)

private theorem ec45655_2140_1_955 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) y l_1 → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add k l_1) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec45655_2140_1_951 p u l i s)

private theorem ec45655_2140_1_956 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) y l_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l_1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec45655_2140_1_951 p u l i s)

private theorem ec45655_2140_1_957 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) y l_1 → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add k l_1) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec45655_2140_1_951 p u l i s)

private theorem ec45655_2140_1_958 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) y l_1 → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add k l_1) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec45655_2140_1_951 p u l i s)

private theorem ec45655_2140_1_963 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_295 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_316 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec45655_2140_1_295 p) (ec45655_2140_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec45655_2140_1_62 p) (ec45655_2140_1_224 p) (ec45655_2140_1_250 p) (ec45655_2140_1_295 p) (ec45655_2140_1_316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec45655_2140_1_193 p (ec45655_2140_1_224 p)) (ec45655_2140_1_295 p) (ec45655_2140_1_362 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec45655_2140_1_62 p) (ec45655_2140_1_224 p) (ec45655_2140_1_228 p) (ec45655_2140_1_298 p) (ec45655_2140_1_362 p) (ec45655_2140_1_78 p) (ec45655_2140_1_230 p) (ec45655_2140_1_568 p)) (ec45655_2140_1_792 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec45655_2140_1_316 p)) (ec45655_2140_1_129 p))

private theorem ec45655_2140_1_965 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_710 p)) (ec45655_2140_1_464 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_49 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_715 p (nat_lit 1) (ec45655_2140_1_464 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec45655_2140_1_923 p)

private theorem ec45655_2140_1_972 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_2140_1_136 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273 (Nat.add ec45655_2140_1_195 ec45655_2140_1_234) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_2140_1_136 (nat_lit 0) (ec45655_2140_1_70 ec45655_2140_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec45655_2140_1_310) (ec45655_2140_1_303 ec45655_2140_1_4 ec45655_2140_1_136 ec45655_2140_1_173 ec45655_2140_1_305) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec45655_2140_1_310 ec45655_2140_1_195 ec45655_2140_1_234 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec45655_2140_1_310 ec45655_2140_1_153 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec45655_2140_1_310 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_2140_1_81 (nat_lit 0) ec45655_2140_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec45655_2140_1_310) (ec45655_2140_1_307 (nat_lit 1) ec45655_2140_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec45655_2140_1_516) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec45655_2140_1_310 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec45655_2140_1_81) ec45655_2140_1_136 ec45655_2140_1_165 ec45655_2140_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec45655_2140_1_310 ec45655_2140_1_81 ec45655_2140_1_91 (nat_lit 1000000) (ec45655_2140_1_303 (nat_lit 1) ec45655_2140_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec45655_2140_1_516)) (ec45655_2140_1_307 ec45655_2140_1_4 ec45655_2140_1_136 ec45655_2140_1_173 ec45655_2140_1_305) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec45655_2140_1_136 ec45655_2140_1_81 Bool.false (nat_lit 1000000) (nat_lit 0) ec45655_2140_1_80)))

private theorem ec45655_2140_1_974 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec45655_2140_1_136) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_53 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec45655_2140_1_136 (ec45655_2140_1_53 p) (ec45655_2140_1_171 p) ec45655_2140_1_972

private theorem ec45655_2140_1_975 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_53 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_2140_1_136 (ec45655_2140_1_53 p) ec45655_2140_1_972 (ec45655_2140_1_171 p)

private theorem ec45655_2140_1_977 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_62 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_53 p) (ec45655_2140_1_62 p) (ec45655_2140_1_975 p) (ec45655_2140_1_132 p)

private theorem ec45655_2140_1_981 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_53 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec45655_2140_1_249 p) (ec45655_2140_1_53 p) Bool.false (nat_lit 10) (nat_lit 1) (ec45655_2140_1_245 p) ((by decide +kernel))).1 (ec45655_2140_1_975 p)

private theorem ec45655_2140_1_985 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_257 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_260 p) (ec45655_2140_1_257 p) ((ec45655_2140_1_220 p).1 (ec45655_2140_1_977 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec45655_2140_1_257 p) (ec45655_2140_1_260 p) (ec45655_2140_1_131 p))

private theorem ec45655_2140_1_989 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_59 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_257 p) (ec45655_2140_1_59 p) (ec45655_2140_1_985 p) (ec45655_2140_1_284 p)

private theorem ec45655_2140_1_1027 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)

private theorem ec45655_2140_1_1029 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)

private theorem ec45655_2140_1_1030 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)

private theorem ec45655_2140_1_1031 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)

private theorem ec45655_2140_1_1032 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec45655_2140_1_1028 p s)

private theorem ec45655_2140_1_1033 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec45655_2140_1_1028 p s)

private theorem ec45655_2140_1_1034 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec45655_2140_1_1028 p s)

private theorem ec45655_2140_1_1035 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec45655_2140_1_1028 p s)

private theorem ec45655_2140_1_1036 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec45655_2140_1_1028 p s)

private theorem ec45655_2140_1_1037 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec45655_2140_1_1028 p s)

private theorem ec45655_2140_1_1038 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec45655_2140_1_1028 p s)

private theorem ec45655_2140_1_1039 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec45655_2140_1_1028 p s)

private theorem ec45655_2140_1_1040 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec45655_2140_1_1028 p s)

private theorem ec45655_2140_1_1041 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec45655_2140_1_1028 p s)

private theorem ec45655_2140_1_1042 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec45655_2140_1_1028 p s)

private theorem ec45655_2140_1_1045 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_29) ec45655_2140_1_644 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec45655_2140_1_29)) (Nat.mul n ec45655_2140_1_644) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1037 p s ec45655_2140_1_29 ec45655_2140_1_644

private theorem ec45655_2140_1_1046 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) ec45655_2140_1_29 ec45655_2140_1_645 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec45655_2140_1_29) (Nat.mul n ec45655_2140_1_645) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1038 p s ec45655_2140_1_29 ec45655_2140_1_645

private theorem ec45655_2140_1_1047 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_33) ec45655_2140_1_654 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec45655_2140_1_33)) (Nat.mul n ec45655_2140_1_654) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1037 p s ec45655_2140_1_33 ec45655_2140_1_654

private theorem ec45655_2140_1_1048 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) ec45655_2140_1_294 (ec45655_2140_1_938 p u l i s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_952 p u l i s ec45655_2140_1_294 (ec45655_2140_1_69 p u i) (ec45655_2140_1_938 p u l i s) (ec45655_2140_1_949 p u l i s)

private theorem ec45655_2140_1_1051 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_250 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_89 (ec45655_2140_1_330 p) (Nat.add ec45655_2140_1_211 ec45655_2140_1_231) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_250 p) (nat_lit 0) ec45655_2140_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec45655_2140_1_364 p)) (ec45655_2140_1_357 p (nat_lit 1) (ec45655_2140_1_250 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec45655_2140_1_614 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec45655_2140_1_364 p) ec45655_2140_1_211 ec45655_2140_1_231 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec45655_2140_1_364 p) ec45655_2140_1_189 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec45655_2140_1_364 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_59 p) (nat_lit 0) ec45655_2140_1_144 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec45655_2140_1_364 p)) (ec45655_2140_1_361 p ec45655_2140_1_21 (ec45655_2140_1_59 p) (ec45655_2140_1_281 p) (ec45655_2140_1_360 p)) (ec45655_2140_1_989 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec45655_2140_1_364 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec45655_2140_1_59 p)) (ec45655_2140_1_250 p) ec45655_2140_1_186 ec45655_2140_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec45655_2140_1_364 p) (ec45655_2140_1_59 p) ec45655_2140_1_146 (nat_lit 4) (ec45655_2140_1_357 p ec45655_2140_1_21 (ec45655_2140_1_59 p) (ec45655_2140_1_281 p) (ec45655_2140_1_360 p))) (ec45655_2140_1_361 p (nat_lit 1) (ec45655_2140_1_250 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec45655_2140_1_614 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec45655_2140_1_250 p) (ec45655_2140_1_59 p) Bool.false (nat_lit 4) (nat_lit 0) (ec45655_2140_1_264 p))))

private theorem ec45655_2140_1_1052 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_714 p) (Nat.add ec45655_2140_1_99 ec45655_2140_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec45655_2140_1_714 p) (ec45655_2140_1_464 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec45655_2140_1_554 p)) ec45655_2140_1_99 ec45655_2140_1_176 (ec45655_2140_1_717 p (nat_lit 1) (ec45655_2140_1_464 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec45655_2140_1_923 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec45655_2140_1_714 p) (ec45655_2140_1_554 p) ec45655_2140_1_144 (nat_lit 4) (ec45655_2140_1_715 p ec45655_2140_1_21 (ec45655_2140_1_554 p) (ec45655_2140_1_479 p) (ec45655_2140_1_713 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec45655_2140_1_554 p) (ec45655_2140_1_459 p) Bool.false (nat_lit 1) (nat_lit 3) (ec45655_2140_1_625 p))

private theorem ec45655_2140_1_1054 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_311 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4004) ec45655_2140_1_47 (ec45655_2140_1_379 p) (Nat.add ec45655_2140_1_200 ec45655_2140_1_244) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_311 p) (nat_lit 0) (ec45655_2140_1_68 ec45655_2140_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec45655_2140_1_408 p)) (ec45655_2140_1_409 p ec45655_2140_1_25 (ec45655_2140_1_311 p) (ec45655_2140_1_169 p) (ec45655_2140_1_407 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec45655_2140_1_408 p) ec45655_2140_1_200 ec45655_2140_1_244 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec45655_2140_1_408 p) ec45655_2140_1_140 Bool.true (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec45655_2140_1_408 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_53 p) (nat_lit 0) ec45655_2140_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec45655_2140_1_408 p)) (ec45655_2140_1_410 p (nat_lit 1) (ec45655_2140_1_53 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec45655_2140_1_688 p)) (ec45655_2140_1_975 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec45655_2140_1_408 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec45655_2140_1_53 p)) (ec45655_2140_1_311 p) ec45655_2140_1_145 ec45655_2140_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec45655_2140_1_408 p) (ec45655_2140_1_53 p) ec45655_2140_1_95 (nat_lit 1000) (ec45655_2140_1_409 p (nat_lit 1) (ec45655_2140_1_53 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec45655_2140_1_688 p))) (ec45655_2140_1_410 p ec45655_2140_1_25 (ec45655_2140_1_311 p) (ec45655_2140_1_169 p) (ec45655_2140_1_407 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec45655_2140_1_311 p) (ec45655_2140_1_53 p) Bool.false (nat_lit 1000) (nat_lit 0) (ec45655_2140_1_297 p))))

private theorem ec45655_2140_1_1080 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_43 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i) (Nat.add ec45655_2140_1_253 ec45655_2140_1_397) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_43 p u i) (nat_lit 0) ec45655_2140_1_162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec45655_2140_1_438 p u l i)) (ec45655_2140_1_846 p u l i) (nat_lit 14) ((by decide +kernel)) (ec45655_2140_1_450 p u l i ec45655_2140_1_253 ec45655_2140_1_397 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec45655_2140_1_438 p u l i) (ec45655_2140_1_43 p u i) l ec45655_2140_1_162 ec45655_2140_1_183 (ec45655_2140_1_846 p u l i) (ec45655_2140_1_441 p u l i ec45655_2140_1_19 l (ec45655_2140_1_142 p u i) (ec45655_2140_1_707 p u l i)) hi) (ec45655_2140_1_450 p u l i ec45655_2140_1_283 ec45655_2140_1_276 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec45655_2140_1_438 p u l i) l (ec45655_2140_1_300 p u i) ec45655_2140_1_188 ec45655_2140_1_209 (ec45655_2140_1_444 p u l i ec45655_2140_1_19 l (ec45655_2140_1_142 p u i) (ec45655_2140_1_707 p u l i)) (ec45655_2140_1_441 p u l i ec45655_2140_1_45 (ec45655_2140_1_300 p u i) (ec45655_2140_1_214 p u l i) (ec45655_2140_1_442 p u l i)) hi') (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec45655_2140_1_438 p u l i) (ec45655_2140_1_300 p u i) (ec45655_2140_1_87 p u i) ec45655_2140_1_207 ec45655_2140_1_181 (ec45655_2140_1_444 p u l i ec45655_2140_1_45 (ec45655_2140_1_300 p u i) (ec45655_2140_1_214 p u l i) (ec45655_2140_1_442 p u l i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec45655_2140_1_438 p u l i) (ec45655_2140_1_43 p u i) ec45655_2140_1_159 (nat_lit 16) (ec45655_2140_1_441 p u l i (nat_lit 1) (ec45655_2140_1_43 p u i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72)) (ec45655_2140_1_800 p u l i))) (ec45655_2140_1_458 p u i))))

private theorem ec45655_2140_1_1081 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero l :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 132) ec45655_2140_1_112 (ec45655_2140_1_401 p u l i) (Nat.add ec45655_2140_1_274 ec45655_2140_1_396) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero l (nat_lit 0) ec45655_2140_1_184 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec45655_2140_1_437 p u l i)) (ec45655_2140_1_799 p u l i) (nat_lit 14) ((by decide +kernel)) (ec45655_2140_1_451 p u l i ec45655_2140_1_274 ec45655_2140_1_396 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec45655_2140_1_437 p u l i) ec45655_2140_1_254 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec45655_2140_1_437 p u l i) (ec45655_2140_1_43 p u i) l ec45655_2140_1_163 ec45655_2140_1_182 (ec45655_2140_1_436 p u l i (nat_lit 1) (ec45655_2140_1_43 p u i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 132)) (ec45655_2140_1_798 p u l i)) (ec45655_2140_1_447 p u l i ec45655_2140_1_1 l (ec45655_2140_1_155 p u i) (ec45655_2140_1_708 p u l i)) hi)) (ec45655_2140_1_451 p u l i ec45655_2140_1_279 ec45655_2140_1_278 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec45655_2140_1_437 p u l i) l (ec45655_2140_1_300 p u i) ec45655_2140_1_184 ec45655_2140_1_210 (ec45655_2140_1_799 p u l i) (ec45655_2140_1_447 p u l i ec45655_2140_1_57 (ec45655_2140_1_300 p u i) (ec45655_2140_1_216 p u l i) (ec45655_2140_1_448 p u l i)) hi') (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec45655_2140_1_437 p u l i) (ec45655_2140_1_300 p u i) (ec45655_2140_1_87 p u i) ec45655_2140_1_204 ec45655_2140_1_175 (ec45655_2140_1_436 p u l i ec45655_2140_1_57 (ec45655_2140_1_300 p u i) (ec45655_2140_1_216 p u l i) (ec45655_2140_1_448 p u l i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec45655_2140_1_437 p u l i) (ec45655_2140_1_43 p u i) ec45655_2140_1_150 (nat_lit 16) (ec45655_2140_1_447 p u l i (nat_lit 1) (ec45655_2140_1_43 p u i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 132)) (ec45655_2140_1_798 p u l i))) (ec45655_2140_1_458 p u i))))

private theorem ec45655_2140_1_1082 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_62 p) (ec45655_2140_1_250 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_62 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_250 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec45655_2140_1_288 p).2.2.2.2.2.2.2.2.2.2.1 ((ec45655_2140_1_288 p).1 (ec45655_2140_1_977 p) (ec45655_2140_1_1051 p))

private theorem ec45655_2140_1_1083 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_59 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec45655_2140_1_164 p).1 (ec45655_2140_1_989 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_311 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec45655_2140_1_1054 p) (ec45655_2140_1_28 p))

private theorem ec45655_2140_1_1084 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) ec45655_2140_1_287 (ec45655_2140_1_924 p u l i s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_952 p u l i s ec45655_2140_1_287 (ec45655_2140_1_506 p u i) (ec45655_2140_1_924 p u l i s) (ec45655_2140_1_1048 p u l i s)

private theorem ec45655_2140_1_1089 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) ec45655_2140_1_280 (ec45655_2140_1_916 p u l i s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_952 p u l i s ec45655_2140_1_280 (ec45655_2140_1_0 s) (ec45655_2140_1_916 p u l i s) (ec45655_2140_1_1084 p u l i s)

private theorem ec45655_2140_1_1091 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec45655_2140_1_387 p).1 (ec45655_2140_1_107 (ec45655_2140_1_327 p) ec45655_2140_1_312 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_249 p) (nat_lit 0) ec45655_2140_1_151 (ec45655_2140_1_368 p) (ec45655_2140_1_616 p) (nat_lit 0) ((by decide +kernel)) (ec45655_2140_1_483 p Bool.true Bool.false (ec45655_2140_1_400 p Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec45655_2140_1_356 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_53 p) (nat_lit 0) ec45655_2140_1_93 (ec45655_2140_1_367 p) (ec45655_2140_1_703 p) (ec45655_2140_1_975 p))) (ec45655_2140_1_910 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_295 p) (ec45655_2140_1_285 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec45655_2140_1_224 p) (ec45655_2140_1_62 p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_250 p) (ec45655_2140_1_224 p) (ec45655_2140_1_1051 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec45655_2140_1_224 p) (ec45655_2140_1_250 p) (ec45655_2140_1_129 p))) (ec45655_2140_1_977 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec45655_2140_1_285 p) (ec45655_2140_1_295 p) (ec45655_2140_1_222 p)))

private theorem ec45655_2140_1_1092 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_249 p) (ec45655_2140_1_285 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_249 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_285 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec45655_2140_1_392 p).2.2.2.2.2.2.1 (ec45655_2140_1_1091 p)

private theorem ec45655_2140_1_1093 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_455 (ec45655_2140_1_1021 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_455 (ec45655_2140_1_261 p) (ec45655_2140_1_1021 p s) (ec45655_2140_1_1030 p s)

private theorem ec45655_2140_1_1094 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_464 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_424 p) (ec45655_2140_1_464 p) ((ec45655_2140_1_421 p).1 (ec45655_2140_1_1091 p)) (ec45655_2140_1_854 p)

private theorem ec45655_2140_1_1095 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) ec45655_2140_1_267 (ec45655_2140_1_911 p u l i s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_952 p u l i s ec45655_2140_1_267 ec45655_2140_1_38 (ec45655_2140_1_911 p u l i s) (ec45655_2140_1_1089 p u l i s)

private theorem ec45655_2140_1_1097 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_459 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1) (nat_lit 4))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec45655_2140_1_554 p) (ec45655_2140_1_459 p) Bool.false (nat_lit 1) (nat_lit 4) (ec45655_2140_1_625 p) ((by decide +kernel))).1 (ec45655_2140_1_1094 p)

private theorem ec45655_2140_1_1098 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) ec45655_2140_1_252 (ec45655_2140_1_907 p u l i s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_952 p u l i s ec45655_2140_1_252 (ec45655_2140_1_9 l) (ec45655_2140_1_907 p u l i s) (ec45655_2140_1_1095 p u l i s)

private theorem ec45655_2140_1_1101 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) ec45655_2140_1_246 (ec45655_2140_1_900 p u l i s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_952 p u l i s ec45655_2140_1_246 ec45655_2140_1_39 (ec45655_2140_1_900 p u l i s) (ec45655_2140_1_1098 p u l i s)

private theorem ec45655_2140_1_1102 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) ↦ (ec45655_2140_1_481 p u i).1 (ec45655_2140_1_1080 p u l i hi hi') (ec45655_2140_1_1094 p)

private theorem ec45655_2140_1_1103 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_43 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_459 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) ↦ (ec45655_2140_1_481 p u i).2.2.2.2.2.2.2.2.2.2.1 (ec45655_2140_1_1102 p u l i hi hi')

private theorem ec45655_2140_1_1104 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_586 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_498 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1) (nat_lit 8))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec45655_2140_1_586 p u i) (ec45655_2140_1_498 p u i) Bool.false (nat_lit 1) (nat_lit 8) (ec45655_2140_1_655 p u i) ((by decide +kernel))).1 (ec45655_2140_1_1102 p u l i hi hi')

private theorem ec45655_2140_1_1105 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) ec45655_2140_1_223 (ec45655_2140_1_893 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_952 p u l i s ec45655_2140_1_223 (ec45655_2140_1_191 l s) (ec45655_2140_1_893 p u i) (ec45655_2140_1_1101 p u l i s)

private theorem ec45655_2140_1_1106 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_453 (ec45655_2140_1_1018 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_453 (ec45655_2140_1_324 p) (ec45655_2140_1_1018 p s) (ec45655_2140_1_1093 p s)

private theorem ec45655_2140_1_1108 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @LE.le Real Real.instLE (ec45655_2140_1_69 p u i) (ec45655_2140_1_9 l) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_439 ec45655_2140_1_406) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_955 p u l i s (ec45655_2140_1_69 p u i) (ec45655_2140_1_9 l) ec45655_2140_1_439 ec45655_2140_1_406 (ec45655_2140_1_950 p u l i s ec45655_2140_1_294 (ec45655_2140_1_69 p u i) (ec45655_2140_1_938 p u l i s) (ec45655_2140_1_949 p u l i s)) (ec45655_2140_1_948 p u l i s ec45655_2140_1_252 (ec45655_2140_1_9 l) (ec45655_2140_1_907 p u l i s) (ec45655_2140_1_1095 p u l i s))

private theorem ec45655_2140_1_1109 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_1085 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_1088 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_1085 ec45655_2140_1_1088) (Bool.or s_1 t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_1085 ec45655_2140_1_1088

private theorem ec45655_2140_1_1110 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (Nat.add ec45655_2140_1_1085 ec45655_2140_1_1088) Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 291486412804) ec45655_2140_1_456 (Nat.add ec45655_2140_1_1085 ec45655_2140_1_1088)) Bool.true → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) (Nat.add ec45655_2140_1_1085 ec45655_2140_1_1088)

private theorem ec45655_2140_1_1111 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_1085 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_1088 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_1085 ec45655_2140_1_1088) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1109 p s Bool.true

private theorem ec45655_2140_1_1112 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_1085 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_1088 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_1085 ec45655_2140_1_1088) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1111 p s Bool.true

private theorem ec45655_2140_1_1116 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_506 p u i) ec45655_2140_1_38) (Nat.add ec45655_2140_1_434 ec45655_2140_1_418) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_956 p u l i s (ec45655_2140_1_506 p u i) ec45655_2140_1_38 ec45655_2140_1_434 ec45655_2140_1_418 (ec45655_2140_1_948 p u l i s ec45655_2140_1_287 (ec45655_2140_1_506 p u i) (ec45655_2140_1_924 p u l i s) (ec45655_2140_1_1048 p u l i s)) (ec45655_2140_1_948 p u l i s ec45655_2140_1_267 ec45655_2140_1_38 (ec45655_2140_1_911 p u l i s) (ec45655_2140_1_1089 p u l i s))

private theorem ec45655_2140_1_1117 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (ec45655_2140_1_592 p u i) ec45655_2140_1_366 → @LE.le Real Real.instLE (ec45655_2140_1_191 l s) (ec45655_2140_1_592 p u i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_390 ec45655_2140_1_366) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_955 p u l i s (ec45655_2140_1_191 l s) (ec45655_2140_1_592 p u i) ec45655_2140_1_390 ec45655_2140_1_366 (ec45655_2140_1_950 p u l i s ec45655_2140_1_223 (ec45655_2140_1_191 l s) (ec45655_2140_1_893 p u i) (ec45655_2140_1_1101 p u l i s))

private theorem ec45655_2140_1_1118 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) ec45655_2140_1_218 (ec45655_2140_1_886 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_952 p u l i s ec45655_2140_1_218 ec45655_2140_1_35 (ec45655_2140_1_886 p u i) (ec45655_2140_1_1105 p u l i s)

private theorem ec45655_2140_1_1119 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)) ec45655_2140_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_309 ec45655_2140_1_218) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_948 p u l i s ec45655_2140_1_218 ec45655_2140_1_35 (ec45655_2140_1_886 p u i) (ec45655_2140_1_1105 p u l i s)

private theorem ec45655_2140_1_1120 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_309 ec45655_2140_1_218) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_950 p u l i s ec45655_2140_1_218 ec45655_2140_1_35 (ec45655_2140_1_886 p u i) (ec45655_2140_1_1105 p u l i s)

private theorem ec45655_2140_1_1121 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_554 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_89 (ec45655_2140_1_710 p) ec45655_2140_1_296 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_554 p) (nat_lit 0) ec45655_2140_1_146 (ec45655_2140_1_719 p) (ec45655_2140_1_922 p) (nat_lit 3) ((by decide +kernel)) (ec45655_2140_1_762 p Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec45655_2140_1_714 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_464 p) (nat_lit 0) ec45655_2140_1_120 (ec45655_2140_1_718 p) (ec45655_2140_1_965 p) (ec45655_2140_1_1094 p)) (ec45655_2140_1_1052 p))

private theorem ec45655_2140_1_1122 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (ec45655_2140_1_554 p) s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_554 p) s (ec45655_2140_1_1121 p)

private theorem ec45655_2140_1_1123 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec45655_2140_1_554 p) s hs (ec45655_2140_1_1121 p)

private theorem ec45655_2140_1_1124 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ ec45655_2140_1_1122 p s hs

private theorem ec45655_2140_1_1126 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) ec45655_2140_1_208 (ec45655_2140_1_872 p u i) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_952 p u l i s ec45655_2140_1_208 ec45655_2140_1_29 (ec45655_2140_1_872 p u i) (ec45655_2140_1_1118 p u l i s)

private theorem ec45655_2140_1_1127 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_309 ec45655_2140_1_208) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_950 p u l i s ec45655_2140_1_208 ec45655_2140_1_29 (ec45655_2140_1_872 p u i) (ec45655_2140_1_1118 p u l i s)

private theorem ec45655_2140_1_1128 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)) ec45655_2140_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_309 ec45655_2140_1_208) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_948 p u l i s ec45655_2140_1_208 ec45655_2140_1_29 (ec45655_2140_1_872 p u i) (ec45655_2140_1_1118 p u l i s)

private theorem ec45655_2140_1_1133 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_299 p) ec45655_2140_1_791 → @Eq Real (ec45655_2140_1_324 p) (ec45655_2140_1_299 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_660 ec45655_2140_1_791) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1041 p s (ec45655_2140_1_324 p) (ec45655_2140_1_299 p) ec45655_2140_1_660 ec45655_2140_1_791 (ec45655_2140_1_1027 p s ec45655_2140_1_453 (ec45655_2140_1_324 p) (ec45655_2140_1_1018 p s) (ec45655_2140_1_1093 p s))

private theorem ec45655_2140_1_1134 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec45655_2140_1_29) (Nat.mul (nat_lit 2) ec45655_2140_1_376) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec45655_2140_1_951 p u l i s) ec45655_2140_1_29 ec45655_2140_1_376 (nat_lit 2) (ec45655_2140_1_1128 p u l i s)

private theorem ec45655_2140_1_1135 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec45655_2140_1_29)) (Nat.mul (nat_lit 3) ec45655_2140_1_375) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec45655_2140_1_951 p u l i s) ec45655_2140_1_29 ec45655_2140_1_375 (nat_lit 3) (ec45655_2140_1_1127 p u l i s)

private theorem ec45655_2140_1_1139 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_9 l) (ec45655_2140_1_0 s))) (Nat.add ec45655_2140_1_403 ec45655_2140_1_428) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_953 p u l i s (ec45655_2140_1_9 l) (ec45655_2140_1_0 s) ec45655_2140_1_403 ec45655_2140_1_428 (ec45655_2140_1_950 p u l i s ec45655_2140_1_252 (ec45655_2140_1_9 l) (ec45655_2140_1_907 p u l i s) (ec45655_2140_1_1095 p u l i s)) (ec45655_2140_1_950 p u l i s ec45655_2140_1_280 (ec45655_2140_1_0 s) (ec45655_2140_1_916 p u l i s) (ec45655_2140_1_1084 p u l i s))

private theorem ec45655_2140_1_1140 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)) (ec45655_2140_1_592 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_309 ec45655_2140_1_180) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_948 p u l i s ec45655_2140_1_180 (ec45655_2140_1_592 p u i) (ec45655_2140_1_790 p) (ec45655_2140_1_1126 p u l i s)

private theorem ec45655_2140_1_1141 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) ec45655_2140_1_180 (ec45655_2140_1_790 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_952 p u l i s ec45655_2140_1_180 (ec45655_2140_1_592 p u i) (ec45655_2140_1_790 p) (ec45655_2140_1_1126 p u l i s)

private theorem ec45655_2140_1_1142 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_592 p u i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_309 ec45655_2140_1_180) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_950 p u l i s ec45655_2140_1_180 (ec45655_2140_1_592 p u i) (ec45655_2140_1_790 p) (ec45655_2140_1_1126 p u l i s)

private theorem ec45655_2140_1_1143 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → ∀ (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_439 ec45655_2140_1_406) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) (s : Real) ↦ ec45655_2140_1_1108 p u l i s (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec45655_2140_1_43 p u i) l hi (ec45655_2140_1_1080 p u l i hi hi'))

private theorem ec45655_2140_1_1146 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_445 (ec45655_2140_1_1017 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_445 ec45655_2140_1_33 (ec45655_2140_1_1017 p s) (ec45655_2140_1_1106 p s)

private theorem ec45655_2140_1_1147 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) ec45655_2140_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_445) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_445 ec45655_2140_1_33 (ec45655_2140_1_1017 p s) (ec45655_2140_1_1106 p s)

private theorem ec45655_2140_1_1148 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_33) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_445) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_445 ec45655_2140_1_33 (ec45655_2140_1_1017 p s) (ec45655_2140_1_1106 p s)

private theorem ec45655_2140_1_1149 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) ec45655_2140_1_39 ec45655_2140_1_399 → @Eq Real ec45655_2140_1_39 ec45655_2140_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_384 ec45655_2140_1_399) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_957 p u l i s ec45655_2140_1_74 ec45655_2140_1_39 ec45655_2140_1_384 ec45655_2140_1_399 (ec45655_2140_1_1135 p u l i s)

private theorem ec45655_2140_1_1150 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → ∀ (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ (ec45655_2140_1_31 l s).1 (ec45655_2140_1_1081 p u l i hi hi') (ec45655_2140_1_1124 p s hs)

private theorem ec45655_2140_1_1151 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → ∀ (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) l s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true l) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true s)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ (ec45655_2140_1_31 l s).2.2.2.2.2.2.2.2.2.2.1 (ec45655_2140_1_1150 p u l i hi hi' s hs)

private theorem ec45655_2140_1_1152 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (ec45655_2140_1_191 l s) ec45655_2140_1_389 → @Eq Real (ec45655_2140_1_191 l s) (ec45655_2140_1_110 l s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_596 ec45655_2140_1_389) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_957 p u l i s (ec45655_2140_1_110 l s) (ec45655_2140_1_191 l s) ec45655_2140_1_596 ec45655_2140_1_389 (ec45655_2140_1_1139 p u l i s)

private theorem ec45655_2140_1_1153 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_560 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_309 ec45655_2140_1_141) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_950 p u l i s ec45655_2140_1_141 (ec45655_2140_1_560 p) (ec45655_2140_1_646 p) (ec45655_2140_1_1141 p u l i s)

private theorem ec45655_2140_1_1154 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)) (ec45655_2140_1_560 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_309 ec45655_2140_1_141) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_948 p u l i s ec45655_2140_1_141 (ec45655_2140_1_560 p) (ec45655_2140_1_646 p) (ec45655_2140_1_1141 p u l i s)

private theorem ec45655_2140_1_1155 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) ec45655_2140_1_141 (ec45655_2140_1_646 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_952 p u l i s ec45655_2140_1_141 (ec45655_2140_1_560 p) (ec45655_2140_1_646 p) (ec45655_2140_1_1141 p u l i s)

private theorem ec45655_2140_1_1156 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → ∀ (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) ec45655_2140_1_584 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_607 ec45655_2140_1_584) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) (s : Real) ↦ ec45655_2140_1_954 p u l i s ec45655_2140_1_607 ec45655_2140_1_584 Bool.false Bool.true (ec45655_2140_1_1143 p u l i hi hi' s)

private theorem ec45655_2140_1_1157 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (ec45655_2140_1_522 p u i) ec45655_2140_1_612 → @Eq Real (ec45655_2140_1_592 p u i) (ec45655_2140_1_522 p u i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_371 ec45655_2140_1_612) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_958 p u l i s (ec45655_2140_1_592 p u i) (ec45655_2140_1_522 p u i) ec45655_2140_1_371 ec45655_2140_1_612 (ec45655_2140_1_1142 p u l i s)

private theorem ec45655_2140_1_1159 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ (ec45655_2140_1_325 p s).1 ((ec45655_2140_1_275 p).1 (ec45655_2140_1_1083 p)) (ec45655_2140_1_1124 p s hs)

private theorem ec45655_2140_1_1160 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec45655_2140_1_308 p) s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_308 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true s)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ (ec45655_2140_1_333 p s).2.2.2.2.2.2.1 (ec45655_2140_1_1159 p s hs)

private theorem ec45655_2140_1_1161 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)) ec45655_2140_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_309 ec45655_2140_1_100) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_948 p u l i s ec45655_2140_1_100 ec45655_2140_1_41 (ec45655_2140_1_610 p) (ec45655_2140_1_1155 p u l i s)

private theorem ec45655_2140_1_1162 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) ec45655_2140_1_100 (ec45655_2140_1_610 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_952 p u l i s ec45655_2140_1_100 ec45655_2140_1_41 (ec45655_2140_1_610 p) (ec45655_2140_1_1155 p u l i s)

private theorem ec45655_2140_1_1163 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_309 ec45655_2140_1_100) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_950 p u l i s ec45655_2140_1_100 ec45655_2140_1_41 (ec45655_2140_1_610 p) (ec45655_2140_1_1155 p u l i s)

private theorem ec45655_2140_1_1164 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (ec45655_2140_1_0 s) ec45655_2140_1_427 → @LE.le Real Real.instLE (ec45655_2140_1_560 p) (ec45655_2140_1_0 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_352 ec45655_2140_1_427) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_955 p u l i s (ec45655_2140_1_560 p) (ec45655_2140_1_0 s) ec45655_2140_1_352 ec45655_2140_1_427 (ec45655_2140_1_1153 p u l i s)

private theorem ec45655_2140_1_1166 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @Eq Real ec45655_2140_1_38 ec45655_2140_1_46 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_419 ec45655_2140_1_398) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_958 p u l i s ec45655_2140_1_38 ec45655_2140_1_46 ec45655_2140_1_419 ec45655_2140_1_398 (ec45655_2140_1_950 p u l i s ec45655_2140_1_267 ec45655_2140_1_38 (ec45655_2140_1_911 p u l i s) (ec45655_2140_1_1089 p u l i s)) (ec45655_2140_1_950 p u l i s ec45655_2140_1_246 ec45655_2140_1_39 (ec45655_2140_1_900 p u l i s) (ec45655_2140_1_1098 p u l i s))

private theorem ec45655_2140_1_1167 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_419 ec45655_2140_1_398) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1166 p u l i s ec45655_2140_1_14

private theorem ec45655_2140_1_1169 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec45655_2140_1_33)) (Nat.mul (nat_lit 6) ec45655_2140_1_654) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1047 p s (nat_lit 6) (ec45655_2140_1_1148 p s)

private theorem ec45655_2140_1_1170 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec45655_2140_1_33)) (Nat.mul (nat_lit 3) ec45655_2140_1_654) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1047 p s (nat_lit 3) (ec45655_2140_1_1148 p s)

private theorem ec45655_2140_1_1171 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec45655_2140_1_33) (Nat.mul (nat_lit 256) ec45655_2140_1_648) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1038 p s ec45655_2140_1_33 ec45655_2140_1_648 (nat_lit 256) (ec45655_2140_1_1147 p s)

private theorem ec45655_2140_1_1173 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_41)) ec45655_2140_1_346 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec45655_2140_1_951 p u l i s) ec45655_2140_1_41 ec45655_2140_1_346 (ec45655_2140_1_1161 p u l i s)

private theorem ec45655_2140_1_1174 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) ec45655_2140_1_71 ec45655_2140_1_382 → @Eq Real ec45655_2140_1_41 ec45655_2140_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_345 ec45655_2140_1_382) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_958 p u l i s ec45655_2140_1_41 ec45655_2140_1_71 ec45655_2140_1_345 ec45655_2140_1_382 (ec45655_2140_1_1163 p u l i s)

private theorem ec45655_2140_1_1175 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) ec45655_2140_1_44 (ec45655_2140_1_523 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_952 p u l i s ec45655_2140_1_44 ec45655_2140_1_255 (ec45655_2140_1_523 p) (ec45655_2140_1_1162 p u l i s)

private theorem ec45655_2140_1_1176 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)) ec45655_2140_1_255 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_309 ec45655_2140_1_44) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_948 p u l i s ec45655_2140_1_44 ec45655_2140_1_255 (ec45655_2140_1_523 p) (ec45655_2140_1_1162 p u l i s)

private theorem ec45655_2140_1_1177 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_309 ec45655_2140_1_44) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_950 p u l i s ec45655_2140_1_44 ec45655_2140_1_255 (ec45655_2140_1_523 p) (ec45655_2140_1_1162 p u l i s)

private theorem ec45655_2140_1_1178 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) ec45655_2140_1_35 ec45655_2140_1_383 → @Eq Real ec45655_2140_1_35 ec45655_2140_1_48 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_346 ec45655_2140_1_383) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_957 p u l i s ec45655_2140_1_48 ec45655_2140_1_35 ec45655_2140_1_346 ec45655_2140_1_383 (ec45655_2140_1_1173 p u l i s)

private theorem ec45655_2140_1_1179 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) ec45655_2140_1_773 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_579 ec45655_2140_1_773) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_954 p u l i s ec45655_2140_1_579 ec45655_2140_1_773 Bool.false Bool.false (ec45655_2140_1_1167 p u l i s)

private theorem ec45655_2140_1_1180 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_309 ec45655_2140_1_17) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_950 p u l i s ec45655_2140_1_17 (ec45655_2140_1_467 p) ec45655_2140_1_185 (ec45655_2140_1_1175 p u l i s)

private theorem ec45655_2140_1_1181 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) ec45655_2140_1_17 ec45655_2140_1_185 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_952 p u l i s ec45655_2140_1_17 (ec45655_2140_1_467 p) ec45655_2140_1_185 (ec45655_2140_1_1175 p u l i s)

private theorem ec45655_2140_1_1182 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)) (ec45655_2140_1_467 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_309 ec45655_2140_1_17) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_948 p u l i s ec45655_2140_1_17 (ec45655_2140_1_467 p) ec45655_2140_1_185 (ec45655_2140_1_1175 p u l i s)

private theorem ec45655_2140_1_1183 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) ec45655_2140_1_29 ec45655_2140_1_376 → @Eq Real ec45655_2140_1_29 ec45655_2140_1_255 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_338 ec45655_2140_1_376) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_957 p u l i s ec45655_2140_1_255 ec45655_2140_1_29 ec45655_2140_1_338 ec45655_2140_1_376 (ec45655_2140_1_1177 p u l i s)

private theorem ec45655_2140_1_1184 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) ec45655_2140_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_435) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_435 ec45655_2140_1_29 (ec45655_2140_1_1014 p s) (ec45655_2140_1_1146 p s)

private theorem ec45655_2140_1_1185 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_435 (ec45655_2140_1_1014 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_435 ec45655_2140_1_29 (ec45655_2140_1_1014 p s) (ec45655_2140_1_1146 p s)

private theorem ec45655_2140_1_1186 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_435) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_435 ec45655_2140_1_29 (ec45655_2140_1_1014 p s) (ec45655_2140_1_1146 p s)

private theorem ec45655_2140_1_1187 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)) ec45655_2140_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_309 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_948 p u l i s (nat_lit 1) ec45655_2140_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec45655_2140_1_1181 p u l i s)

private theorem ec45655_2140_1_1188 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_81) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_309 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_950 p u l i s (nat_lit 1) ec45655_2140_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec45655_2140_1_1181 p u l i s)

private theorem ec45655_2140_1_1189 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_35) ec45655_2140_1_386 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_467 p) ec45655_2140_1_35)) (Nat.add ec45655_2140_1_328 ec45655_2140_1_386) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_953 p u l i s (ec45655_2140_1_467 p) ec45655_2140_1_35 ec45655_2140_1_328 ec45655_2140_1_386 (ec45655_2140_1_1180 p u l i s)

private theorem ec45655_2140_1_1193 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) ec45655_2140_1_42 ec45655_2140_1_540 → @Eq Real ec45655_2140_1_42 ec45655_2140_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_662 ec45655_2140_1_540) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1035 p s ec45655_2140_1_77 ec45655_2140_1_42 ec45655_2140_1_662 ec45655_2140_1_540 (ec45655_2140_1_1169 p s)

private theorem ec45655_2140_1_1194 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) ec45655_2140_1_34 ec45655_2140_1_550 → @Eq Real ec45655_2140_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec45655_2140_1_33) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_663 ec45655_2140_1_550) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1035 p s (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec45655_2140_1_33) ec45655_2140_1_34 ec45655_2140_1_663 ec45655_2140_1_550 (ec45655_2140_1_1170 p s)

private theorem ec45655_2140_1_1195 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) ec45655_2140_1_255 ec45655_2140_1_335 → @Eq Real ec45655_2140_1_255 ec45655_2140_1_81 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_323 ec45655_2140_1_335) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_957 p u l i s ec45655_2140_1_81 ec45655_2140_1_255 ec45655_2140_1_323 ec45655_2140_1_335 (ec45655_2140_1_1188 p u l i s)

private theorem ec45655_2140_1_1196 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_2140_1_81 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add (nat_lit 0) ec45655_2140_1_318) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec45655_2140_1_951 p u l i s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_2140_1_81 (nat_lit 0) ec45655_2140_1_318 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec45655_2140_1_951 p u l i s)) (ec45655_2140_1_1187 p u l i s)

private theorem ec45655_2140_1_1197 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add (nat_lit 0) ec45655_2140_1_318) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1196 p u l i s OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec45655_2140_1_1198 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec45655_2140_1_29)) (Nat.mul (nat_lit 6) ec45655_2140_1_644) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1045 p s (nat_lit 6) (ec45655_2140_1_1186 p s)

private theorem ec45655_2140_1_1199 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec45655_2140_1_29) (Nat.mul (nat_lit 1) ec45655_2140_1_645) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1046 p s (nat_lit 1) (ec45655_2140_1_1184 p s)

private theorem ec45655_2140_1_1200 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec45655_2140_1_29) (Nat.mul (nat_lit 2) ec45655_2140_1_645) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1046 p s (nat_lit 2) (ec45655_2140_1_1184 p s)

private theorem ec45655_2140_1_1201 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec45655_2140_1_29)) (Nat.mul (nat_lit 3) ec45655_2140_1_644) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1045 p s (nat_lit 3) (ec45655_2140_1_1186 p s)

private theorem ec45655_2140_1_1202 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_69 p u i) (ec45655_2140_1_467 p)) (Nat.add ec45655_2140_1_446 ec45655_2140_1_331) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_956 p u l i s (ec45655_2140_1_69 p u i) (ec45655_2140_1_467 p) ec45655_2140_1_446 ec45655_2140_1_331 (ec45655_2140_1_948 p u l i s ec45655_2140_1_294 (ec45655_2140_1_69 p u i) (ec45655_2140_1_938 p u l i s) (ec45655_2140_1_949 p u l i s)) (ec45655_2140_1_1182 p u l i s)

private theorem ec45655_2140_1_1203 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) ec45655_2140_1_473 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_326 ec45655_2140_1_473) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_954 p u l i s ec45655_2140_1_326 ec45655_2140_1_473 Bool.true Bool.false (ec45655_2140_1_1197 p u l i s)

private theorem ec45655_2140_1_1204 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @LE.le Real Real.instLE (ec45655_2140_1_560 p) (ec45655_2140_1_0 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_352 ec45655_2140_1_427) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1164 p u l i s (ec45655_2140_1_948 p u l i s ec45655_2140_1_280 (ec45655_2140_1_0 s) (ec45655_2140_1_916 p u l i s) (ec45655_2140_1_1084 p u l i s))

private theorem ec45655_2140_1_1205 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_429 (ec45655_2140_1_1012 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_429 (ec45655_2140_1_304 p) (ec45655_2140_1_1012 p s) (ec45655_2140_1_1185 p s)

private theorem ec45655_2140_1_1206 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_304 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_429) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_429 (ec45655_2140_1_304 p) (ec45655_2140_1_1012 p s) (ec45655_2140_1_1185 p s)

private theorem ec45655_2140_1_1207 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (ec45655_2140_1_304 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_429) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_429 (ec45655_2140_1_304 p) (ec45655_2140_1_1012 p s) (ec45655_2140_1_1185 p s)

private theorem ec45655_2140_1_1209 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_42) ec45655_2140_1_542 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2140_1_65 ec45655_2140_1_42)) (Nat.add ec45655_2140_1_652 ec45655_2140_1_542) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1042 p s ec45655_2140_1_65 ec45655_2140_1_42 ec45655_2140_1_652 ec45655_2140_1_542 (ec45655_2140_1_1198 p s)

private theorem ec45655_2140_1_1210 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_34) ec45655_2140_1_552 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2140_1_74 ec45655_2140_1_34)) (Nat.add ec45655_2140_1_651 ec45655_2140_1_552) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1042 p s ec45655_2140_1_74 ec45655_2140_1_34 ec45655_2140_1_651 ec45655_2140_1_552 (ec45655_2140_1_1201 p s)

private theorem ec45655_2140_1_1211 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) ec45655_2140_1_33 ec45655_2140_1_648 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2140_1_84 ec45655_2140_1_33) (Nat.add ec45655_2140_1_650 ec45655_2140_1_648) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1032 p s ec45655_2140_1_84 ec45655_2140_1_33 ec45655_2140_1_650 ec45655_2140_1_648 (ec45655_2140_1_1199 p s)

private theorem ec45655_2140_1_1212 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @Eq Real ec45655_2140_1_39 ec45655_2140_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_384 ec45655_2140_1_399) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1149 p u l i s (ec45655_2140_1_948 p u l i s ec45655_2140_1_246 ec45655_2140_1_39 (ec45655_2140_1_900 p u l i s) (ec45655_2140_1_1098 p u l i s))

private theorem ec45655_2140_1_1213 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_384 ec45655_2140_1_399) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1212 p u l i s ec45655_2140_1_125

private theorem ec45655_2140_1_1217 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_324 p) ec45655_2140_1_659 → @Eq Real (ec45655_2140_1_304 p) (ec45655_2140_1_324 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_639 ec45655_2140_1_659) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1041 p s (ec45655_2140_1_304 p) (ec45655_2140_1_324 p) ec45655_2140_1_639 ec45655_2140_1_659 (ec45655_2140_1_1206 p s)

private theorem ec45655_2140_1_1218 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @Eq Real (ec45655_2140_1_191 l s) (ec45655_2140_1_110 l s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_596 ec45655_2140_1_389) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1152 p u l i s (ec45655_2140_1_948 p u l i s ec45655_2140_1_223 (ec45655_2140_1_191 l s) (ec45655_2140_1_893 p u i) (ec45655_2140_1_1101 p u l i s))

private theorem ec45655_2140_1_1219 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @LE.le Real Real.instLE (ec45655_2140_1_191 l s) (ec45655_2140_1_592 p u i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_390 ec45655_2140_1_366) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1117 p u l i s (ec45655_2140_1_1140 p u l i s)

private theorem ec45655_2140_1_1220 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) ec45655_2140_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_416) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_416 ec45655_2140_1_32 (ec45655_2140_1_1009 p s) (ec45655_2140_1_1205 p s)

private theorem ec45655_2140_1_1221 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_416) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_416 ec45655_2140_1_32 (ec45655_2140_1_1009 p s) (ec45655_2140_1_1205 p s)

private theorem ec45655_2140_1_1222 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_416 (ec45655_2140_1_1009 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_416 ec45655_2140_1_32 (ec45655_2140_1_1009 p s) (ec45655_2140_1_1205 p s)

private theorem ec45655_2140_1_1223 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @Eq Real (ec45655_2140_1_506 p u i) (ec45655_2140_1_494 p u i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_433 ec45655_2140_1_549) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_958 p u l i s (ec45655_2140_1_506 p u i) (ec45655_2140_1_494 p u i) ec45655_2140_1_433 ec45655_2140_1_549 (ec45655_2140_1_950 p u l i s ec45655_2140_1_287 (ec45655_2140_1_506 p u i) (ec45655_2140_1_924 p u l i s) (ec45655_2140_1_1048 p u l i s)) (ec45655_2140_1_1202 p u l i s)

private theorem ec45655_2140_1_1224 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @Eq Real (ec45655_2140_1_592 p u i) (ec45655_2140_1_522 p u i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_371 ec45655_2140_1_612) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1157 p u l i s (ec45655_2140_1_1116 p u l i s)

private theorem ec45655_2140_1_1230 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) ec45655_2140_1_174 ec45655_2140_1_818 → @Eq Real ec45655_2140_1_32 ec45655_2140_1_174 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_636 ec45655_2140_1_818) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1041 p s ec45655_2140_1_32 ec45655_2140_1_174 ec45655_2140_1_636 ec45655_2140_1_818 (ec45655_2140_1_1221 p s)

private theorem ec45655_2140_1_1234 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @Eq Real ec45655_2140_1_35 ec45655_2140_1_48 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_346 ec45655_2140_1_383) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1178 p u l i s (ec45655_2140_1_1119 p u l i s)

private theorem ec45655_2140_1_1235 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_346 ec45655_2140_1_383) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1234 p u l i s ec45655_2140_1_13

private theorem ec45655_2140_1_1236 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_98 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_404) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_404 (ec45655_2140_1_98 p) (ec45655_2140_1_1006 p s) (ec45655_2140_1_1222 p s)

private theorem ec45655_2140_1_1237 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (ec45655_2140_1_98 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_404) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_404 (ec45655_2140_1_98 p) (ec45655_2140_1_1006 p s) (ec45655_2140_1_1222 p s)

private theorem ec45655_2140_1_1238 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_404 (ec45655_2140_1_1006 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_404 (ec45655_2140_1_98 p) (ec45655_2140_1_1006 p s) (ec45655_2140_1_1222 p s)

private theorem ec45655_2140_1_1241 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) ec45655_2140_1_561 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_530 ec45655_2140_1_561) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_954 p u l i s ec45655_2140_1_530 ec45655_2140_1_561 Bool.false Bool.false (ec45655_2140_1_1235 p u l i s)

private theorem ec45655_2140_1_1242 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_467 p) ec45655_2140_1_35)) (Nat.add ec45655_2140_1_328 ec45655_2140_1_386) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1189 p u l i s (ec45655_2140_1_1120 p u l i s)

private theorem ec45655_2140_1_1243 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @Eq Real ec45655_2140_1_41 ec45655_2140_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_345 ec45655_2140_1_382) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1174 p u l i s (ec45655_2140_1_1134 p u l i s)

private theorem ec45655_2140_1_1244 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_345 ec45655_2140_1_382) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1243 p u l i s ec45655_2140_1_126

private theorem ec45655_2140_1_1245 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @Eq Real ec45655_2140_1_29 ec45655_2140_1_255 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_338 ec45655_2140_1_376) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1183 p u l i s (ec45655_2140_1_1128 p u l i s)

private theorem ec45655_2140_1_1246 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_338 ec45655_2140_1_376) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1245 p u l i s (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec45655_2140_1_1247 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_951 p u l i s) (ec45655_2140_1_560 p) ec45655_2140_1_354 → @Eq Real (ec45655_2140_1_560 p) (ec45655_2140_1_488 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_512 ec45655_2140_1_354) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_957 p u l i s (ec45655_2140_1_488 p) (ec45655_2140_1_560 p) ec45655_2140_1_512 ec45655_2140_1_354 (ec45655_2140_1_1242 p u l i s)

private theorem ec45655_2140_1_1248 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) ec45655_2140_1_524 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_513 ec45655_2140_1_524) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_954 p u l i s ec45655_2140_1_513 ec45655_2140_1_524 Bool.false Bool.false (ec45655_2140_1_1246 p u l i s)

private theorem ec45655_2140_1_1249 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_30) ec45655_2140_1_531 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_98 p) ec45655_2140_1_30)) (Nat.add ec45655_2140_1_630 ec45655_2140_1_531) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1042 p s (ec45655_2140_1_98 p) ec45655_2140_1_30 ec45655_2140_1_630 ec45655_2140_1_531 (ec45655_2140_1_1236 p s)

private theorem ec45655_2140_1_1250 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_113 p) ec45655_2140_1_573 → @LE.le Real Real.instLE (ec45655_2140_1_98 p) (ec45655_2140_1_113 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_630 ec45655_2140_1_573) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1039 p s (ec45655_2140_1_98 p) (ec45655_2140_1_113 p) ec45655_2140_1_630 ec45655_2140_1_573 (ec45655_2140_1_1236 p s)

private theorem ec45655_2140_1_1251 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) ec45655_2140_1_32 ec45655_2140_1_635 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_98 p) ec45655_2140_1_32) (Nat.add ec45655_2140_1_631 ec45655_2140_1_635) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1032 p s (ec45655_2140_1_98 p) ec45655_2140_1_32 ec45655_2140_1_631 ec45655_2140_1_635 (ec45655_2140_1_1237 p s)

private theorem ec45655_2140_1_1253 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_352 ec45655_2140_1_427) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ ec45655_2140_1_1204 p u l i s (ec45655_2140_1_1123 p s hs)

private theorem ec45655_2140_1_1254 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (ec45655_2140_1_290 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_394) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_394 (ec45655_2140_1_290 p) (ec45655_2140_1_1004 p s) (ec45655_2140_1_1238 p s)

private theorem ec45655_2140_1_1255 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_394 (ec45655_2140_1_1004 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_394 (ec45655_2140_1_290 p) (ec45655_2140_1_1004 p s) (ec45655_2140_1_1238 p s)

private theorem ec45655_2140_1_1256 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_290 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_394) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_394 (ec45655_2140_1_290 p) (ec45655_2140_1_1004 p s) (ec45655_2140_1_1238 p s)

private theorem ec45655_2140_1_1260 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real (ec45655_2140_1_304 p) (ec45655_2140_1_324 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_639 ec45655_2140_1_659) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1217 p s (ec45655_2140_1_1029 p s ec45655_2140_1_453 (ec45655_2140_1_324 p) (ec45655_2140_1_1018 p s) (ec45655_2140_1_1093 p s))

private theorem ec45655_2140_1_1261 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → ∀ (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_433 ec45655_2140_1_549) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) (s : Real) ↦ ec45655_2140_1_1223 p u l i s (ec45655_2140_1_1103 p u l i hi hi')

private theorem ec45655_2140_1_1262 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_304 p) ec45655_2140_1_638 → @Eq Real (ec45655_2140_1_290 p) (ec45655_2140_1_304 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_624 ec45655_2140_1_638) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1041 p s (ec45655_2140_1_290 p) (ec45655_2140_1_304 p) ec45655_2140_1_624 ec45655_2140_1_638 (ec45655_2140_1_1256 p s)

private theorem ec45655_2140_1_1263 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_639 ec45655_2140_1_659) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1260 p s (ec45655_2140_1_963 p)

private theorem ec45655_2140_1_1264 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @Eq Real ec45655_2140_1_255 ec45655_2140_1_81 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_323 ec45655_2140_1_335) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1195 p u l i s (ec45655_2140_1_1176 p u l i s)

private theorem ec45655_2140_1_1265 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_323 ec45655_2140_1_335) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1264 p u l i s ec45655_2140_1_313

private theorem ec45655_2140_1_1266 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → ∀ (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_371 ec45655_2140_1_612) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) (s : Real) ↦ ec45655_2140_1_1224 p u l i s (ec45655_2140_1_1104 p u l i hi hi')

private theorem ec45655_2140_1_1267 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_258 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_388) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_388 (ec45655_2140_1_258 p) (ec45655_2140_1_999 p s) (ec45655_2140_1_1255 p s)

private theorem ec45655_2140_1_1268 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (ec45655_2140_1_258 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_388) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_388 (ec45655_2140_1_258 p) (ec45655_2140_1_999 p s) (ec45655_2140_1_1255 p s)

private theorem ec45655_2140_1_1269 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_388 (ec45655_2140_1_999 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_388 (ec45655_2140_1_258 p) (ec45655_2140_1_999 p s) (ec45655_2140_1_1255 p s)

private theorem ec45655_2140_1_1270 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → ∀ (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) ec45655_2140_1_696 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_693 ec45655_2140_1_696) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) (s : Real) ↦ ec45655_2140_1_954 p u l i s ec45655_2140_1_693 ec45655_2140_1_696 Bool.false Bool.false (ec45655_2140_1_1261 p u l i hi hi' s)

private theorem ec45655_2140_1_1272 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2140_1_84 ec45655_2140_1_33) (Nat.add ec45655_2140_1_650 ec45655_2140_1_648) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1211 p s (ec45655_2140_1_1147 p s)

private theorem ec45655_2140_1_1274 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 65535)) ec45655_2140_1_812) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_812 Bool.false (nat_lit 65535) (ec45655_2140_1_1263 p s)

private theorem ec45655_2140_1_1276 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_290 p) ec45655_2140_1_623 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_258 p) (ec45655_2140_1_290 p)) (Nat.add ec45655_2140_1_618 ec45655_2140_1_623) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1032 p s (ec45655_2140_1_258 p) (ec45655_2140_1_290 p) ec45655_2140_1_618 ec45655_2140_1_623 (ec45655_2140_1_1268 p s)

private theorem ec45655_2140_1_1280 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_199 p) ec45655_2140_1_795 → @Eq Real (ec45655_2140_1_258 p) (ec45655_2140_1_199 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_617 ec45655_2140_1_795) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1041 p s (ec45655_2140_1_258 p) (ec45655_2140_1_199 p) ec45655_2140_1_617 ec45655_2140_1_795 (ec45655_2140_1_1267 p s)

private theorem ec45655_2140_1_1281 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → ∀ (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_596 ec45655_2140_1_389) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ ec45655_2140_1_1218 p u l i s (ec45655_2140_1_1151 p u l i hi hi' s hs)

private theorem ec45655_2140_1_1282 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_385 (ec45655_2140_1_996 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_385 (ec45655_2140_1_40 p) (ec45655_2140_1_996 p s) (ec45655_2140_1_1269 p s)

private theorem ec45655_2140_1_1283 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (ec45655_2140_1_40 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_385) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_385 (ec45655_2140_1_40 p) (ec45655_2140_1_996 p s) (ec45655_2140_1_1269 p s)

private theorem ec45655_2140_1_1284 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_40 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_385) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_385 (ec45655_2140_1_40 p) (ec45655_2140_1_996 p s) (ec45655_2140_1_1269 p s)

private theorem ec45655_2140_1_1285 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_746 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_821 ec45655_2140_1_746) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_821 ec45655_2140_1_746 Bool.false Bool.false (ec45655_2140_1_1274 p s)

private theorem ec45655_2140_1_1288 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_123 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_377) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_377 (ec45655_2140_1_123 p) (ec45655_2140_1_992 p s) (ec45655_2140_1_1282 p s)

private theorem ec45655_2140_1_1289 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_377 (ec45655_2140_1_992 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_377 (ec45655_2140_1_123 p) (ec45655_2140_1_992 p s) (ec45655_2140_1_1282 p s)

private theorem ec45655_2140_1_1290 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (ec45655_2140_1_123 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_377) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_377 (ec45655_2140_1_123 p) (ec45655_2140_1_992 p s) (ec45655_2140_1_1282 p s)

private theorem ec45655_2140_1_1295 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) ec45655_2140_1_41 ec45655_2140_1_471 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_123 p) ec45655_2140_1_41) (Nat.add ec45655_2140_1_600 ec45655_2140_1_471) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1032 p s (ec45655_2140_1_123 p) ec45655_2140_1_41 ec45655_2140_1_600 ec45655_2140_1_471 (ec45655_2140_1_1290 p s)

private theorem ec45655_2140_1_1296 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_40 p)) ec45655_2140_1_611 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_123 p) (ec45655_2140_1_40 p))) (Nat.add ec45655_2140_1_598 ec45655_2140_1_611) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1042 p s (ec45655_2140_1_123 p) (ec45655_2140_1_40 p) ec45655_2140_1_598 ec45655_2140_1_611 (ec45655_2140_1_1288 p s)

private theorem ec45655_2140_1_1299 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @Eq Real (ec45655_2140_1_560 p) (ec45655_2140_1_488 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_512 ec45655_2140_1_354) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1247 p u l i s (ec45655_2140_1_1154 p u l i s)

private theorem ec45655_2140_1_1300 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_415 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_372) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_372 (ec45655_2140_1_415 p) (ec45655_2140_1_983 p s) (ec45655_2140_1_1289 p s)

private theorem ec45655_2140_1_1301 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (ec45655_2140_1_415 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_372) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_372 (ec45655_2140_1_415 p) (ec45655_2140_1_983 p s) (ec45655_2140_1_1289 p s)

private theorem ec45655_2140_1_1302 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_372 (ec45655_2140_1_983 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_372 (ec45655_2140_1_415 p) (ec45655_2140_1_983 p s) (ec45655_2140_1_1289 p s)

private theorem ec45655_2140_1_1306 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_415 p))) ec45655_2140_1_594 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1034 p s (ec45655_2140_1_415 p) ec45655_2140_1_594 (ec45655_2140_1_1301 p s)

private theorem ec45655_2140_1_1308 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_395 p) ec45655_2140_1_788 → @Eq Real (ec45655_2140_1_415 p) (ec45655_2140_1_395 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_595 ec45655_2140_1_788) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1041 p s (ec45655_2140_1_415 p) (ec45655_2140_1_395 p) ec45655_2140_1_595 ec45655_2140_1_788 (ec45655_2140_1_1300 p s)

private theorem ec45655_2140_1_1309 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_353 (ec45655_2140_1_976 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_353 (ec45655_2140_1_431 p) (ec45655_2140_1_976 p s) (ec45655_2140_1_1302 p s)

private theorem ec45655_2140_1_1310 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_431 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_353) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_353 (ec45655_2140_1_431 p) (ec45655_2140_1_976 p s) (ec45655_2140_1_1302 p s)

private theorem ec45655_2140_1_1311 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (ec45655_2140_1_431 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_353) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_353 (ec45655_2140_1_431 p) (ec45655_2140_1_976 p s) (ec45655_2140_1_1302 p s)

private theorem ec45655_2140_1_1312 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_431 p) ec45655_2140_1_588 → @Eq Real (ec45655_2140_1_431 p) (ec45655_2140_1_425 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_594 ec45655_2140_1_588) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1035 p s (ec45655_2140_1_425 p) (ec45655_2140_1_431 p) ec45655_2140_1_594 ec45655_2140_1_588 (ec45655_2140_1_1306 p s)

private theorem ec45655_2140_1_1316 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_467 p) ec45655_2140_1_514 → @Eq Real (ec45655_2140_1_467 p) (ec45655_2140_1_431 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_587 ec45655_2140_1_514) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1035 p s (ec45655_2140_1_431 p) (ec45655_2140_1_467 p) ec45655_2140_1_587 ec45655_2140_1_514 (ec45655_2140_1_1310 p s)

private theorem ec45655_2140_1_1317 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_342 (ec45655_2140_1_969 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_342 (ec45655_2140_1_221 p) (ec45655_2140_1_969 p s) (ec45655_2140_1_1309 p s)

private theorem ec45655_2140_1_1318 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_221 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_342) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_342 (ec45655_2140_1_221 p) (ec45655_2140_1_969 p s) (ec45655_2140_1_1309 p s)

private theorem ec45655_2140_1_1319 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (ec45655_2140_1_221 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_342) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_342 (ec45655_2140_1_221 p) (ec45655_2140_1_969 p s) (ec45655_2140_1_1309 p s)

private theorem ec45655_2140_1_1320 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_512 ec45655_2140_1_354) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1299 p u l i s (ec45655_2140_1_1097 p)

private theorem ec45655_2140_1_1324 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_530 ec45655_2140_1_561) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1241 p u l i s (ec45655_2140_1_1213 p u l i s)

private theorem ec45655_2140_1_1325 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) ec45655_2140_1_556 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_641 ec45655_2140_1_556) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_954 p u l i s ec45655_2140_1_641 ec45655_2140_1_556 Bool.false Bool.false (ec45655_2140_1_1320 p u l i s)

private theorem ec45655_2140_1_1326 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec45655_2140_1_221 p))) (Nat.mul (nat_lit 40) ec45655_2140_1_583) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1037 p s (ec45655_2140_1_221 p) ec45655_2140_1_583 (nat_lit 40) (ec45655_2140_1_1318 p s)

private theorem ec45655_2140_1_1327 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_339 (ec45655_2140_1_964 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_339 (ec45655_2140_1_113 p) (ec45655_2140_1_964 p s) (ec45655_2140_1_1317 p s)

private theorem ec45655_2140_1_1328 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (ec45655_2140_1_113 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_339) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_339 (ec45655_2140_1_113 p) (ec45655_2140_1_964 p s) (ec45655_2140_1_1317 p s)

private theorem ec45655_2140_1_1329 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_113 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_339) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_339 (ec45655_2140_1_113 p) (ec45655_2140_1_964 p s) (ec45655_2140_1_1317 p s)

private theorem ec45655_2140_1_1330 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_326 ec45655_2140_1_473) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1203 p u l i s (ec45655_2140_1_1265 p u l i s)

private theorem ec45655_2140_1_1331 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real (ec45655_2140_1_290 p) (ec45655_2140_1_304 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_624 ec45655_2140_1_638) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1262 p s (ec45655_2140_1_1207 p s)

private theorem ec45655_2140_1_1332 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_322 p) ec45655_2140_1_555 → @Eq Real (ec45655_2140_1_322 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec45655_2140_1_221 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_589 ec45655_2140_1_555) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1035 p s (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec45655_2140_1_221 p)) (ec45655_2140_1_322 p) ec45655_2140_1_589 ec45655_2140_1_555 (ec45655_2140_1_1326 p s)

private theorem ec45655_2140_1_1333 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_624 ec45655_2140_1_638) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1331 p s (ec45655_2140_1_477 p)

private theorem ec45655_2140_1_1334 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_98 p) ec45655_2140_1_32) (Nat.add ec45655_2140_1_631 ec45655_2140_1_635) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1251 p s (ec45655_2140_1_1220 p s)

private theorem ec45655_2140_1_1338 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec45655_2140_1_113 p))) (Nat.mul (nat_lit 500) ec45655_2140_1_576) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1037 p s (ec45655_2140_1_113 p) ec45655_2140_1_576 (nat_lit 500) (ec45655_2140_1_1329 p s)

private theorem ec45655_2140_1_1339 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_261 p) ec45655_2140_1_664 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_113 p) (ec45655_2140_1_261 p)) (Nat.add ec45655_2140_1_573 ec45655_2140_1_664) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1032 p s (ec45655_2140_1_113 p) (ec45655_2140_1_261 p) ec45655_2140_1_573 ec45655_2140_1_664 (ec45655_2140_1_1328 p s)

private theorem ec45655_2140_1_1340 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_270 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_332) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_332 (ec45655_2140_1_270 p) (ec45655_2140_1_960 p s) (ec45655_2140_1_1327 p s)

private theorem ec45655_2140_1_1341 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_332 (ec45655_2140_1_960 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_332 (ec45655_2140_1_270 p) (ec45655_2140_1_960 p s) (ec45655_2140_1_1327 p s)

private theorem ec45655_2140_1_1342 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (ec45655_2140_1_270 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_332) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_332 (ec45655_2140_1_270 p) (ec45655_2140_1_960 p s) (ec45655_2140_1_1327 p s)

private theorem ec45655_2140_1_1343 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 65535)) ec45655_2140_1_796) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_796 Bool.false (nat_lit 65535) (ec45655_2140_1_1333 p s)

private theorem ec45655_2140_1_1346 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_270 p) ec45655_2140_1_570 → @Eq Real (ec45655_2140_1_270 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec45655_2140_1_113 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_578 ec45655_2140_1_570) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1035 p s (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec45655_2140_1_113 p)) (ec45655_2140_1_270 p) ec45655_2140_1_578 ec45655_2140_1_570 (ec45655_2140_1_1338 p s)

private theorem ec45655_2140_1_1349 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_269 p) ec45655_2140_1_486 → @Eq Real (ec45655_2140_1_269 p) (ec45655_2140_1_270 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_569 ec45655_2140_1_486) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1035 p s (ec45655_2140_1_270 p) (ec45655_2140_1_269 p) ec45655_2140_1_569 ec45655_2140_1_486 (ec45655_2140_1_1340 p s)

private theorem ec45655_2140_1_1350 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_513 ec45655_2140_1_524) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1248 p u l i s (ec45655_2140_1_1244 p u l i s)

private theorem ec45655_2140_1_1351 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_321 (ec45655_2140_1_945 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_321 (ec45655_2140_1_0 s) (ec45655_2140_1_945 p s) (ec45655_2140_1_1341 p s)

private theorem ec45655_2140_1_1352 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_0 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_321) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_321 (ec45655_2140_1_0 s) (ec45655_2140_1_945 p s) (ec45655_2140_1_1341 p s)

private theorem ec45655_2140_1_1353 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (ec45655_2140_1_0 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_321) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_321 (ec45655_2140_1_0 s) (ec45655_2140_1_945 p s) (ec45655_2140_1_1341 p s)

private theorem ec45655_2140_1_1357 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_889 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_801 ec45655_2140_1_889) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_801 ec45655_2140_1_889 Bool.false Bool.false (ec45655_2140_1_1343 p s)

private theorem ec45655_2140_1_1358 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) ec45655_2140_1_722 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_705 ec45655_2140_1_722) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_954 p u l i s ec45655_2140_1_705 ec45655_2140_1_722 Bool.false Bool.false (ec45655_2140_1_1350 p u l i s)

private theorem ec45655_2140_1_1360 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_113 p) (ec45655_2140_1_261 p)) (Nat.add ec45655_2140_1_573 ec45655_2140_1_664) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1339 p s (ec45655_2140_1_1029 p s ec45655_2140_1_455 (ec45655_2140_1_261 p) (ec45655_2140_1_1021 p s) (ec45655_2140_1_1030 p s))

private theorem ec45655_2140_1_1361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_302 (ec45655_2140_1_935 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_302 (ec45655_2140_1_322 p) (ec45655_2140_1_935 p s) (ec45655_2140_1_1351 p s)

private theorem ec45655_2140_1_1362 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_322 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_302) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_302 (ec45655_2140_1_322 p) (ec45655_2140_1_935 p s) (ec45655_2140_1_1351 p s)

private theorem ec45655_2140_1_1363 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (ec45655_2140_1_322 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_302) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_302 (ec45655_2140_1_322 p) (ec45655_2140_1_935 p s) (ec45655_2140_1_1351 p s)

private theorem ec45655_2140_1_1366 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real ec45655_2140_1_32 ec45655_2140_1_174 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_636 ec45655_2140_1_818) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1230 p s (ec45655_2140_1_1272 p s)

private theorem ec45655_2140_1_1367 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_636 ec45655_2140_1_818) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1366 p s ec45655_2140_1_192

private theorem ec45655_2140_1_1373 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_0 s)) ec45655_2140_1_564 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_322 p) (ec45655_2140_1_0 s))) (Nat.add ec45655_2140_1_557 ec45655_2140_1_564) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1042 p s (ec45655_2140_1_322 p) (ec45655_2140_1_0 s) ec45655_2140_1_557 ec45655_2140_1_564 (ec45655_2140_1_1362 p s)

private theorem ec45655_2140_1_1374 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) ec45655_2140_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_292) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_292 ec45655_2140_1_34 (ec45655_2140_1_932 p s) (ec45655_2140_1_1361 p s)

private theorem ec45655_2140_1_1375 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_292 (ec45655_2140_1_932 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_292 ec45655_2140_1_34 (ec45655_2140_1_932 p s) (ec45655_2140_1_1361 p s)

private theorem ec45655_2140_1_1376 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_34) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_292) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_292 ec45655_2140_1_34 (ec45655_2140_1_932 p s) (ec45655_2140_1_1361 p s)

private theorem ec45655_2140_1_1377 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 65535)) ec45655_2140_1_888) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_888 Bool.false (nat_lit 65535) (ec45655_2140_1_1367 p s)

private theorem ec45655_2140_1_1382 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_286 (ec45655_2140_1_919 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_286 (ec45655_2140_1_350 p s) (ec45655_2140_1_919 p s) (ec45655_2140_1_1375 p s)

private theorem ec45655_2140_1_1383 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_350 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_286) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_286 (ec45655_2140_1_350 p s) (ec45655_2140_1_919 p s) (ec45655_2140_1_1375 p s)

private theorem ec45655_2140_1_1384 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (ec45655_2140_1_350 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_286) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_286 (ec45655_2140_1_350 p s) (ec45655_2140_1_919 p s) (ec45655_2140_1_1375 p s)

private theorem ec45655_2140_1_1388 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_258 p) (ec45655_2140_1_290 p)) (Nat.add ec45655_2140_1_618 ec45655_2140_1_623) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1276 p s (ec45655_2140_1_1254 p s)

private theorem ec45655_2140_1_1390 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → ∀ (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_607 ec45655_2140_1_584) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) (s : Real) ↦ ec45655_2140_1_1156 p u l i hi hi' s (ec45655_2140_1_1330 p u l i s)

private theorem ec45655_2140_1_1391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec45655_2140_1_350 p s))) (Nat.mul (nat_lit 65536) ec45655_2140_1_546) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1037 p s (ec45655_2140_1_350 p s) ec45655_2140_1_546 (nat_lit 65536) (ec45655_2140_1_1383 p s)

private theorem ec45655_2140_1_1392 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → ∀ (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_693 ec45655_2140_1_696) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) (s : Real) ↦ ec45655_2140_1_1270 p u l i hi hi' s (ec45655_2140_1_1266 p u l i hi hi' s)

private theorem ec45655_2140_1_1393 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) ec45655_2140_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_282) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_282 ec45655_2140_1_42 (ec45655_2140_1_913 p s) (ec45655_2140_1_1382 p s)

private theorem ec45655_2140_1_1394 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_282) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_282 ec45655_2140_1_42 (ec45655_2140_1_913 p s) (ec45655_2140_1_1382 p s)

private theorem ec45655_2140_1_1395 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_282 (ec45655_2140_1_913 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_282 ec45655_2140_1_42 (ec45655_2140_1_913 p s) (ec45655_2140_1_1382 p s)

private theorem ec45655_2140_1_1396 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → ∀ (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) ec45655_2140_1_871 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_770 ec45655_2140_1_871) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) (s : Real) ↦ ec45655_2140_1_954 p u l i s ec45655_2140_1_770 ec45655_2140_1_871 Bool.true Bool.false (ec45655_2140_1_1390 p u l i hi hi' s)

private theorem ec45655_2140_1_1400 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_344 p s) ec45655_2140_1_134) ec45655_2140_1_695 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec45655_2140_1_350 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_344 p s) ec45655_2140_1_134) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_551 ec45655_2140_1_695) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1033 p s (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec45655_2140_1_350 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_344 p s) ec45655_2140_1_134) ec45655_2140_1_551 ec45655_2140_1_695 (ec45655_2140_1_1391 p s)

private theorem ec45655_2140_1_1401 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) ec45655_2140_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_263) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_263 ec45655_2140_1_35 (ec45655_2140_1_908 p s) (ec45655_2140_1_1395 p s)

private theorem ec45655_2140_1_1402 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_263 (ec45655_2140_1_908 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_263 ec45655_2140_1_35 (ec45655_2140_1_908 p s) (ec45655_2140_1_1395 p s)

private theorem ec45655_2140_1_1403 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_263) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_263 ec45655_2140_1_35 (ec45655_2140_1_908 p s) (ec45655_2140_1_1395 p s)

private theorem ec45655_2140_1_1404 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real (ec45655_2140_1_324 p) (ec45655_2140_1_299 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_660 ec45655_2140_1_791) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1133 p s (ec45655_2140_1_1360 p s)

private theorem ec45655_2140_1_1405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) ec45655_2140_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_251) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_251 ec45655_2140_1_30 (ec45655_2140_1_903 p s) (ec45655_2140_1_1402 p s)

private theorem ec45655_2140_1_1406 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_251 (ec45655_2140_1_903 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_251 ec45655_2140_1_30 (ec45655_2140_1_903 p s) (ec45655_2140_1_1402 p s)

private theorem ec45655_2140_1_1407 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_251) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_251 ec45655_2140_1_30 (ec45655_2140_1_903 p s) (ec45655_2140_1_1402 p s)

private theorem ec45655_2140_1_1412 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_344 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_236) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_236 (ec45655_2140_1_344 p s) (ec45655_2140_1_879 p) (ec45655_2140_1_1406 p s)

private theorem ec45655_2140_1_1413 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (ec45655_2140_1_344 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_236) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_236 (ec45655_2140_1_344 p s) (ec45655_2140_1_879 p) (ec45655_2140_1_1406 p s)

private theorem ec45655_2140_1_1414 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_236 (ec45655_2140_1_879 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_236 (ec45655_2140_1_344 p s) (ec45655_2140_1_879 p) (ec45655_2140_1_1406 p s)

private theorem ec45655_2140_1_1415 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_660 ec45655_2140_1_791) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1404 p s (ec45655_2140_1_1082 p)

private theorem ec45655_2140_1_1420 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) ec45655_2140_1_81 ec45655_2140_1_465 → @LE.le Real Real.instLE (ec45655_2140_1_344 p s) ec45655_2140_1_81 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_526 ec45655_2140_1_465) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1039 p s (ec45655_2140_1_344 p s) ec45655_2140_1_81 ec45655_2140_1_526 ec45655_2140_1_465 (ec45655_2140_1_1412 p s)

private theorem ec45655_2140_1_1421 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) ec45655_2140_1_134 ec45655_2140_1_469 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_344 p s) ec45655_2140_1_134) (Nat.add ec45655_2140_1_525 ec45655_2140_1_469) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1032 p s (ec45655_2140_1_344 p s) ec45655_2140_1_134 ec45655_2140_1_525 ec45655_2140_1_469 (ec45655_2140_1_1413 p s)

private theorem ec45655_2140_1_1422 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_227) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_227 ec45655_2140_1_37 (ec45655_2140_1_869 p) (ec45655_2140_1_1414 p s)

private theorem ec45655_2140_1_1423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) ec45655_2140_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_227) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_227 ec45655_2140_1_37 (ec45655_2140_1_869 p) (ec45655_2140_1_1414 p s)

private theorem ec45655_2140_1_1424 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_227 (ec45655_2140_1_869 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_227 ec45655_2140_1_37 (ec45655_2140_1_869 p) (ec45655_2140_1_1414 p s)

private theorem ec45655_2140_1_1425 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 65535)) ec45655_2140_1_877) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_877 Bool.false (nat_lit 65535) (ec45655_2140_1_1415 p s)

private theorem ec45655_2140_1_1426 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_123 p) (ec45655_2140_1_40 p))) (Nat.add ec45655_2140_1_598 ec45655_2140_1_611) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1296 p s (ec45655_2140_1_1284 p s)

private theorem ec45655_2140_1_1427 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) ec45655_2140_1_168 ec45655_2140_1_474 → @Eq Real ec45655_2140_1_168 ec45655_2140_1_37 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_519 ec45655_2140_1_474) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1035 p s ec45655_2140_1_37 ec45655_2140_1_168 ec45655_2140_1_519 ec45655_2140_1_474 (ec45655_2140_1_1422 p s)

private theorem ec45655_2140_1_1429 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_217) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_217 (ec45655_2140_1_467 p) (ec45655_2140_1_823 p) (ec45655_2140_1_1424 p s)

private theorem ec45655_2140_1_1430 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (ec45655_2140_1_467 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_217) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_217 (ec45655_2140_1_467 p) (ec45655_2140_1_823 p) (ec45655_2140_1_1424 p s)

private theorem ec45655_2140_1_1431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_217 (ec45655_2140_1_823 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_217 (ec45655_2140_1_467 p) (ec45655_2140_1_823 p) (ec45655_2140_1_1424 p s)

private theorem ec45655_2140_1_1432 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real ec45655_2140_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec45655_2140_1_33) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_663 ec45655_2140_1_550) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1194 p s (ec45655_2140_1_1374 p s)

private theorem ec45655_2140_1_1433 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_663 ec45655_2140_1_550) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1432 p s (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 125) (nat_lit 3) (nat_lit 5) ((by decide +kernel)))

private theorem ec45655_2140_1_1434 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_870 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_881 ec45655_2140_1_870) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_881 ec45655_2140_1_870 Bool.false Bool.false (ec45655_2140_1_1425 p s)

private theorem ec45655_2140_1_1438 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_641 ec45655_2140_1_556) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ ec45655_2140_1_1325 p u l i s (ec45655_2140_1_1253 p u l i s hs)

private theorem ec45655_2140_1_1439 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (ec45655_2140_1_98 p) (ec45655_2140_1_113 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_630 ec45655_2140_1_573) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1250 p s (ec45655_2140_1_1328 p s)

private theorem ec45655_2140_1_1440 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_221 p) ec45655_2140_1_577 → @Eq Real (ec45655_2140_1_221 p) (ec45655_2140_1_135 p (ec45655_2140_1_40 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_781 ec45655_2140_1_577) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1035 p s (ec45655_2140_1_135 p (ec45655_2140_1_40 p)) (ec45655_2140_1_221 p) ec45655_2140_1_781 ec45655_2140_1_577 (ec45655_2140_1_1426 p s)

private theorem ec45655_2140_1_1441 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_35) ec45655_2140_1_535 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_467 p) ec45655_2140_1_35)) (Nat.add ec45655_2140_1_510 ec45655_2140_1_535) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1042 p s (ec45655_2140_1_467 p) ec45655_2140_1_35 ec45655_2140_1_510 ec45655_2140_1_535 (ec45655_2140_1_1429 p s)

private theorem ec45655_2140_1_1442 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_560 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_205) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_205 (ec45655_2140_1_560 p) (ec45655_2140_1_687 p) (ec45655_2140_1_1431 p s)

private theorem ec45655_2140_1_1443 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_205 (ec45655_2140_1_687 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_205 (ec45655_2140_1_560 p) (ec45655_2140_1_687 p) (ec45655_2140_1_1431 p s)

private theorem ec45655_2140_1_1444 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (ec45655_2140_1_560 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_205) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_205 (ec45655_2140_1_560 p) (ec45655_2140_1_687 p) (ec45655_2140_1_1431 p s)

private theorem ec45655_2140_1_1445 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_630 ec45655_2140_1_573) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1439 p s (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec45655_2140_1_53 p) (ec45655_2140_1_62 p) (ec45655_2140_1_132 p) (ec45655_2140_1_975 p))

private theorem ec45655_2140_1_1446 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 2621439)) ec45655_2140_1_783) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_783 Bool.false (nat_lit 2621439) (ec45655_2140_1_1433 p s)

private theorem ec45655_2140_1_1450 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2140_1_74 ec45655_2140_1_34)) (Nat.add ec45655_2140_1_651 ec45655_2140_1_552) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1210 p s (ec45655_2140_1_1376 p s)

private theorem ec45655_2140_1_1454 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_178 (ec45655_2140_1_567 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_178 (ec45655_2140_1_320 p) (ec45655_2140_1_567 p) (ec45655_2140_1_1443 p s)

private theorem ec45655_2140_1_1455 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_320 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_178) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_178 (ec45655_2140_1_320 p) (ec45655_2140_1_567 p) (ec45655_2140_1_1443 p s)

private theorem ec45655_2140_1_1456 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (ec45655_2140_1_320 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_178) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_178 (ec45655_2140_1_320 p) (ec45655_2140_1_567 p) (ec45655_2140_1_1443 p s)

private theorem ec45655_2140_1_1457 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_0 s) ec45655_2140_1_565 → @LE.le Real Real.instLE (ec45655_2140_1_560 p) (ec45655_2140_1_0 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_507 ec45655_2140_1_565) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1039 p s (ec45655_2140_1_560 p) (ec45655_2140_1_0 s) ec45655_2140_1_507 ec45655_2140_1_565 (ec45655_2140_1_1442 p s)

private theorem ec45655_2140_1_1458 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 1277886463)) ec45655_2140_1_777) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_777 Bool.false (nat_lit 1277886463) (ec45655_2140_1_1445 p s)

private theorem ec45655_2140_1_1459 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_735 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_786 ec45655_2140_1_735) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_786 ec45655_2140_1_735 Bool.false Bool.false (ec45655_2140_1_1446 p s)

private theorem ec45655_2140_1_1460 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real ec45655_2140_1_42 ec45655_2140_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_662 ec45655_2140_1_540) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1193 p s (ec45655_2140_1_1393 p s)

private theorem ec45655_2140_1_1461 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_662 ec45655_2140_1_540) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1460 p s ec45655_2140_1_133

private theorem ec45655_2140_1_1463 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_154) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_154 ec45655_2140_1_255 (ec45655_2140_1_466 p) (ec45655_2140_1_1454 p s)

private theorem ec45655_2140_1_1464 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_154 (ec45655_2140_1_466 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_154 ec45655_2140_1_255 (ec45655_2140_1_466 p) (ec45655_2140_1_1454 p s)

private theorem ec45655_2140_1_1465 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) ec45655_2140_1_255 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_154) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_154 ec45655_2140_1_255 (ec45655_2140_1_466 p) (ec45655_2140_1_1454 p s)

private theorem ec45655_2140_1_1466 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) ec45655_2140_1_30 ec45655_2140_1_533 → @Eq Real ec45655_2140_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2140_1_74 ec45655_2140_1_34) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_776 ec45655_2140_1_533) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1035 p s (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2140_1_74 ec45655_2140_1_34) ec45655_2140_1_30 ec45655_2140_1_776 ec45655_2140_1_533 (ec45655_2140_1_1450 p s)

private theorem ec45655_2140_1_1467 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_40 p) ec45655_2140_1_608 → @LE.le Real Real.instLE (ec45655_2140_1_320 p) (ec45655_2140_1_40 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_497 ec45655_2140_1_608) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1039 p s (ec45655_2140_1_320 p) (ec45655_2140_1_40 p) ec45655_2140_1_497 ec45655_2140_1_608 (ec45655_2140_1_1455 p s)

private theorem ec45655_2140_1_1469 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_736 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_784 ec45655_2140_1_736) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_784 ec45655_2140_1_736 Bool.false Bool.false (ec45655_2140_1_1458 p s)

private theorem ec45655_2140_1_1473 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 1280442367)) ec45655_2140_1_775) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_775 Bool.false (nat_lit 1280442367) (ec45655_2140_1_1461 p s)

private theorem ec45655_2140_1_1474 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_269 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_90) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_90 (ec45655_2140_1_269 p) ec45655_2140_1_337 (ec45655_2140_1_1464 p s)

private theorem ec45655_2140_1_1475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_90 ec45655_2140_1_337 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_90 (ec45655_2140_1_269 p) ec45655_2140_1_337 (ec45655_2140_1_1464 p s)

private theorem ec45655_2140_1_1476 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (ec45655_2140_1_269 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_90) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_90 (ec45655_2140_1_269 p) ec45655_2140_1_337 (ec45655_2140_1_1464 p s)

private theorem ec45655_2140_1_1477 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec45655_2140_1_255)) (Nat.mul (nat_lit 594) ec45655_2140_1_492) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1037 p s ec45655_2140_1_255 ec45655_2140_1_492 (nat_lit 594) (ec45655_2140_1_1463 p s)

private theorem ec45655_2140_1_1478 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) ec45655_2140_1_29 ec45655_2140_1_645 → @Eq Real ec45655_2140_1_29 ec45655_2140_1_255 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_492 ec45655_2140_1_645) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1035 p s ec45655_2140_1_255 ec45655_2140_1_29 ec45655_2140_1_492 ec45655_2140_1_645 (ec45655_2140_1_1463 p s)

private theorem ec45655_2140_1_1480 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2140_1_65 ec45655_2140_1_42)) (Nat.add ec45655_2140_1_652 ec45655_2140_1_542) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1209 p s (ec45655_2140_1_1394 p s)

private theorem ec45655_2140_1_1481 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real (ec45655_2140_1_258 p) (ec45655_2140_1_199 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_617 ec45655_2140_1_795) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1280 p s (ec45655_2140_1_1334 p s)

private theorem ec45655_2140_1_1482 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_168) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_58) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_58 ec45655_2140_1_168 ec45655_2140_1_248 (ec45655_2140_1_1475 p s)

private theorem ec45655_2140_1_1483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_58 ec45655_2140_1_248 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_58 ec45655_2140_1_168 ec45655_2140_1_248 (ec45655_2140_1_1475 p s)

private theorem ec45655_2140_1_1484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) ec45655_2140_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_58) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_58 ec45655_2140_1_168 ec45655_2140_1_248 (ec45655_2140_1_1475 p s)

private theorem ec45655_2140_1_1486 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_123 p) ec45655_2140_1_600 → @LE.le Real Real.instLE (ec45655_2140_1_269 p) (ec45655_2140_1_123 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_487 ec45655_2140_1_600) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1039 p s (ec45655_2140_1_269 p) (ec45655_2140_1_123 p) ec45655_2140_1_487 ec45655_2140_1_600 (ec45655_2140_1_1474 p s)

private theorem ec45655_2140_1_1487 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) ec45655_2140_1_88 ec45655_2140_1_657 → @LE.le Real Real.instLE ec45655_2140_1_268 ec45655_2140_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_496 ec45655_2140_1_657) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1039 p s ec45655_2140_1_268 ec45655_2140_1_88 ec45655_2140_1_496 ec45655_2140_1_657 (ec45655_2140_1_1477 p s)

private theorem ec45655_2140_1_1488 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_617 ec45655_2140_1_795) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1481 p s (ec45655_2140_1_981 p)

private theorem ec45655_2140_1_1492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) ec45655_2140_1_37 ec45655_2140_1_521 → @Eq Real ec45655_2140_1_37 ec45655_2140_1_179 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_771 ec45655_2140_1_521) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1035 p s ec45655_2140_1_179 ec45655_2140_1_37 ec45655_2140_1_771 ec45655_2140_1_521 (ec45655_2140_1_1480 p s)

private theorem ec45655_2140_1_1494 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 ec45655_2140_1_8) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s ec45655_2140_1_8 ec45655_2140_1_41 ec45655_2140_1_172 (ec45655_2140_1_1483 p s)

private theorem ec45655_2140_1_1495 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s) ec45655_2140_1_8 ec45655_2140_1_172 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1031 p s ec45655_2140_1_8 ec45655_2140_1_41 ec45655_2140_1_172 (ec45655_2140_1_1483 p s)

private theorem ec45655_2140_1_1496 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) ec45655_2140_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 ec45655_2140_1_8) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s ec45655_2140_1_8 ec45655_2140_1_41 ec45655_2140_1_172 (ec45655_2140_1_1483 p s)

private theorem ec45655_2140_1_1497 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_98 p) ec45655_2140_1_631 → @LE.le Real Real.instLE ec45655_2140_1_168 (ec45655_2140_1_98 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_476 ec45655_2140_1_631) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1039 p s ec45655_2140_1_168 (ec45655_2140_1_98 p) ec45655_2140_1_476 ec45655_2140_1_631 (ec45655_2140_1_1482 p s)

private theorem ec45655_2140_1_1498 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 65535)) ec45655_2140_1_874) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_874 Bool.false (nat_lit 65535) (ec45655_2140_1_1488 p s)

private theorem ec45655_2140_1_1501 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real (ec45655_2140_1_431 p) (ec45655_2140_1_425 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_594 ec45655_2140_1_588) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1312 p s (ec45655_2140_1_1311 p s)

private theorem ec45655_2140_1_1502 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_594 ec45655_2140_1_588) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1501 p s (ec45655_2140_1_422 p)

private theorem ec45655_2140_1_1503 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) ec45655_2140_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1029 p s (nat_lit 1) ec45655_2140_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 291486412804)) (ec45655_2140_1_1495 p s)

private theorem ec45655_2140_1_1504 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_81) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1027 p s (nat_lit 1) ec45655_2140_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 291486412804)) (ec45655_2140_1_1495 p s)

private theorem ec45655_2140_1_1505 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_41)) ec45655_2140_1_471 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1034 p s ec45655_2140_1_41 ec45655_2140_1_471 (ec45655_2140_1_1496 p s)

private theorem ec45655_2140_1_1506 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) ec45655_2140_1_71 ec45655_2140_1_647 → @Eq Real ec45655_2140_1_41 ec45655_2140_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_468 ec45655_2140_1_647) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1041 p s ec45655_2140_1_41 ec45655_2140_1_71 ec45655_2140_1_468 ec45655_2140_1_647 (ec45655_2140_1_1494 p s)

private theorem ec45655_2140_1_1510 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_837 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_876 ec45655_2140_1_837) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_876 ec45655_2140_1_837 Bool.false Bool.false (ec45655_2140_1_1498 p s)

private theorem ec45655_2140_1_1511 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec45655_2140_1_81) (Nat.mul (nat_lit 1048576) ec45655_2140_1_465) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1038 p s ec45655_2140_1_81 ec45655_2140_1_465 (nat_lit 1048576) (ec45655_2140_1_1503 p s)

private theorem ec45655_2140_1_1512 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 65535)) ec45655_2140_1_768) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_768 Bool.false (nat_lit 65535) (ec45655_2140_1_1502 p s)

private theorem ec45655_2140_1_1513 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) ec45655_2140_1_255 ec45655_2140_1_493 → @Eq Real ec45655_2140_1_255 ec45655_2140_1_81 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_463 ec45655_2140_1_493) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1035 p s ec45655_2140_1_81 ec45655_2140_1_255 ec45655_2140_1_463 ec45655_2140_1_493 (ec45655_2140_1_1504 p s)

private theorem ec45655_2140_1_1514 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) ec45655_2140_1_35 ec45655_2140_1_538 → @Eq Real ec45655_2140_1_35 ec45655_2140_1_48 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_471 ec45655_2140_1_538) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1035 p s ec45655_2140_1_48 ec45655_2140_1_35 ec45655_2140_1_471 ec45655_2140_1_538 (ec45655_2140_1_1505 p s)

private theorem ec45655_2140_1_1515 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_579 ec45655_2140_1_773) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ ec45655_2140_1_1179 p u l i s (ec45655_2140_1_1438 p u l i s hs)

private theorem ec45655_2140_1_1521 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_2140_1_81 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add (nat_lit 0) ec45655_2140_1_465) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1033 p s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec45655_2140_1_81 (nat_lit 0) ec45655_2140_1_465 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec45655_2140_1_1028 p s)) (ec45655_2140_1_1503 p s)

private theorem ec45655_2140_1_1522 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add (nat_lit 0) ec45655_2140_1_465) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1521 p s OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec45655_2140_1_1523 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) ec45655_2140_1_927 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_860 ec45655_2140_1_927) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ ec45655_2140_1_954 p u l i s ec45655_2140_1_860 ec45655_2140_1_927 Bool.false Bool.false (ec45655_2140_1_1515 p u l i s hs)

private theorem ec45655_2140_1_1525 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 25533396478)) ec45655_2140_1_472) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_472 Bool.true (nat_lit 25533396478) (ec45655_2140_1_1522 p s)

private theorem ec45655_2140_1_1529 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_98 p) ec45655_2140_1_30)) (Nat.add ec45655_2140_1_630 ec45655_2140_1_531) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1249 p s (ec45655_2140_1_1407 p s)

private theorem ec45655_2140_1_1536 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_320 p) ec45655_2140_1_500 → @Eq Real (ec45655_2140_1_320 p) (ec45655_2140_1_128 p ec45655_2140_1_30) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_760 ec45655_2140_1_500) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1035 p s (ec45655_2140_1_128 p ec45655_2140_1_30) (ec45655_2140_1_320 p) ec45655_2140_1_760 ec45655_2140_1_500 (ec45655_2140_1_1529 p s)

private theorem ec45655_2140_1_1539 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real ec45655_2140_1_29 ec45655_2140_1_255 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_492 ec45655_2140_1_645) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1478 p s (ec45655_2140_1_1184 p s)

private theorem ec45655_2140_1_1540 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_492 ec45655_2140_1_645) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1539 p s (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec45655_2140_1_1545 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE ec45655_2140_1_268 ec45655_2140_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_496 ec45655_2140_1_657) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1487 p s (ec45655_2140_1_1171 p s)

private theorem ec45655_2140_1_1546 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_496 ec45655_2140_1_657) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1545 p s ec45655_2140_1_203

private theorem ec45655_2140_1_1553 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 7690190847)) ec45655_2140_1_752) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_752 Bool.false (nat_lit 7690190847) (ec45655_2140_1_1540 p s)

private theorem ec45655_2140_1_1555 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 30040831)) ec45655_2140_1_758) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_758 Bool.false (nat_lit 30040831) (ec45655_2140_1_1546 p s)

private theorem ec45655_2140_1_1556 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_705 ec45655_2140_1_722) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_1358 p u l i s (ec45655_2140_1_1324 p u l i s)

private theorem ec45655_2140_1_1559 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_765 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_754 ec45655_2140_1_765) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_754 ec45655_2140_1_765 Bool.false Bool.false (ec45655_2140_1_1553 p s)

private theorem ec45655_2140_1_1567 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real (ec45655_2140_1_270 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec45655_2140_1_113 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_578 ec45655_2140_1_570) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1346 p s (ec45655_2140_1_1342 p s)

private theorem ec45655_2140_1_1568 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_578 ec45655_2140_1_570) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1567 p s (ec45655_2140_1_220 p).2.1

private theorem ec45655_2140_1_1569 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real (ec45655_2140_1_415 p) (ec45655_2140_1_395 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_595 ec45655_2140_1_788) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1308 p s (ec45655_2140_1_1388 p s)

private theorem ec45655_2140_1_1570 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 2555903)) ec45655_2140_1_759) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_759 Bool.false (nat_lit 2555903) (ec45655_2140_1_1568 p s)

private theorem ec45655_2140_1_1575 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real ec45655_2140_1_41 ec45655_2140_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_468 ec45655_2140_1_647) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1506 p s (ec45655_2140_1_1200 p s)

private theorem ec45655_2140_1_1576 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_468 ec45655_2140_1_647) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1575 p s ec45655_2140_1_126

private theorem ec45655_2140_1_1578 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real (ec45655_2140_1_322 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec45655_2140_1_221 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_589 ec45655_2140_1_555) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1332 p s (ec45655_2140_1_1363 p s)

private theorem ec45655_2140_1_1579 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_589 ec45655_2140_1_555) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1578 p s (ec45655_2140_1_275 p).2.1

private theorem ec45655_2140_1_1580 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_732 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_764 ec45655_2140_1_732) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_764 ec45655_2140_1_732 Bool.false Bool.false (ec45655_2140_1_1570 p s)

private theorem ec45655_2140_1_1581 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 131071)) ec45655_2140_1_739) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_739 Bool.false (nat_lit 131071) (ec45655_2140_1_1576 p s)

private theorem ec45655_2140_1_1582 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 65535)) ec45655_2140_1_756) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_756 Bool.false (nat_lit 65535) (ec45655_2140_1_1579 p s)

private theorem ec45655_2140_1_1587 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_595 ec45655_2140_1_788) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1569 p s (ec45655_2140_1_1092 p)

private theorem ec45655_2140_1_1588 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_772 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_761 ec45655_2140_1_772) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_761 ec45655_2140_1_772 Bool.false Bool.false (ec45655_2140_1_1582 p s)

private theorem ec45655_2140_1_1593 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE ec45655_2140_1_168 (ec45655_2140_1_98 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_476 ec45655_2140_1_631) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1497 p s (ec45655_2140_1_1237 p s)

private theorem ec45655_2140_1_1594 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_322 p) (ec45655_2140_1_0 s))) (Nat.add ec45655_2140_1_557 ec45655_2140_1_564) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1373 p s (ec45655_2140_1_1352 p s)

private theorem ec45655_2140_1_1595 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 65535)) ec45655_2140_1_868) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_868 Bool.false (nat_lit 65535) (ec45655_2140_1_1587 p s)

private theorem ec45655_2140_1_1596 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_476 ec45655_2140_1_631) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1593 p s (ec45655_2140_1_974 p)

private theorem ec45655_2140_1_1598 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_801 ec45655_2140_1_889) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1357 p s (ec45655_2140_1_1377 p s)

private theorem ec45655_2140_1_1603 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_350 p s) ec45655_2140_1_547 → @Eq Real (ec45655_2140_1_350 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_322 p) (ec45655_2140_1_0 s)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_738 ec45655_2140_1_547) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1035 p s (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_322 p) (ec45655_2140_1_0 s)) (ec45655_2140_1_350 p s) ec45655_2140_1_738 ec45655_2140_1_547 (ec45655_2140_1_1594 p s)

private theorem ec45655_2140_1_1605 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 1280442367)) ec45655_2140_1_730) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_730 Bool.false (nat_lit 1280442367) (ec45655_2140_1_1596 p s)

private theorem ec45655_2140_1_1606 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (ec45655_2140_1_320 p) (ec45655_2140_1_40 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_497 ec45655_2140_1_608) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1467 p s (ec45655_2140_1_1283 p s)

private theorem ec45655_2140_1_1610 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_897 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_937 ec45655_2140_1_897) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_937 ec45655_2140_1_897 Bool.false Bool.false (ec45655_2140_1_1598 p s)

private theorem ec45655_2140_1_1615 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_497 ec45655_2140_1_608) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1606 p s (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec45655_2140_1_311 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec45655_2140_1_28 p) (ec45655_2140_1_1054 p))

private theorem ec45655_2140_1_1621 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 2621439)) ec45655_2140_1_729) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_729 Bool.false (nat_lit 2621439) (ec45655_2140_1_1615 p s)

private theorem ec45655_2140_1_1622 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real (ec45655_2140_1_467 p) (ec45655_2140_1_431 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_587 ec45655_2140_1_514) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1316 p s (ec45655_2140_1_1430 p s)

private theorem ec45655_2140_1_1623 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_587 ec45655_2140_1_514) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1622 p s (ec45655_2140_1_855 p)

private theorem ec45655_2140_1_1628 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (ec45655_2140_1_269 p) (ec45655_2140_1_123 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_487 ec45655_2140_1_600) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1486 p s (ec45655_2140_1_1290 p s)

private theorem ec45655_2140_1_1629 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 65535)) ec45655_2140_1_728) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_728 Bool.false (nat_lit 65535) (ec45655_2140_1_1623 p s)

private theorem ec45655_2140_1_1632 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real (ec45655_2140_1_221 p) (ec45655_2140_1_135 p (ec45655_2140_1_40 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_781 ec45655_2140_1_577) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1440 p s (ec45655_2140_1_1319 p s)

private theorem ec45655_2140_1_1633 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_487 ec45655_2140_1_600) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1628 p s (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec45655_2140_1_257 p) (ec45655_2140_1_59 p) (ec45655_2140_1_284 p) (ec45655_2140_1_985 p))

private theorem ec45655_2140_1_1638 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 2555903)) ec45655_2140_1_724) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_724 Bool.false (nat_lit 2555903) (ec45655_2140_1_1633 p s)

private theorem ec45655_2140_1_1639 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_781 ec45655_2140_1_577) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1632 p s ((ec45655_2140_1_164 p).2.2.2.2.2.2.2.2.2.2.1 (ec45655_2140_1_1083 p))

private theorem ec45655_2140_1_1640 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_123 p) ec45655_2140_1_41) (Nat.add ec45655_2140_1_600 ec45655_2140_1_471) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1295 p s (ec45655_2140_1_1496 p s)

private theorem ec45655_2140_1_1644 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_853 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_726 ec45655_2140_1_853) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_726 ec45655_2140_1_853 Bool.false Bool.false (ec45655_2140_1_1638 p s)

private theorem ec45655_2140_1_1645 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 2621439)) ec45655_2140_1_864) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_864 Bool.false (nat_lit 2621439) (ec45655_2140_1_1639 p s)

private theorem ec45655_2140_1_1648 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_813 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_867 ec45655_2140_1_813) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_867 ec45655_2140_1_813 Bool.false Bool.true (ec45655_2140_1_1645 p s)

private theorem ec45655_2140_1_1652 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (ec45655_2140_1_560 p) (ec45655_2140_1_0 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_507 ec45655_2140_1_565) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1457 p s (ec45655_2140_1_1353 p s)

private theorem ec45655_2140_1_1654 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real (ec45655_2140_1_261 p) (ec45655_2140_1_135 p ec45655_2140_1_41) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_665 ec45655_2140_1_720) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1041 p s (ec45655_2140_1_261 p) (ec45655_2140_1_135 p ec45655_2140_1_41) ec45655_2140_1_665 ec45655_2140_1_720 (ec45655_2140_1_1027 p s ec45655_2140_1_455 (ec45655_2140_1_261 p) (ec45655_2140_1_1021 p s) (ec45655_2140_1_1030 p s)) (ec45655_2140_1_1640 p s)

private theorem ec45655_2140_1_1657 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_665 ec45655_2140_1_720) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1654 p s ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec45655_2140_1_250 p) (ec45655_2140_1_59 p) Bool.false (nat_lit 4) (nat_lit 1) (ec45655_2140_1_264 p) ((by decide +kernel))).1 (ec45655_2140_1_989 p))

private theorem ec45655_2140_1_1659 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real (ec45655_2140_1_269 p) (ec45655_2140_1_270 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_569 ec45655_2140_1_486) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1349 p s (ec45655_2140_1_1476 p s)

private theorem ec45655_2140_1_1660 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_569 ec45655_2140_1_486) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1659 p s (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec45655_2140_1_257 p) (ec45655_2140_1_260 p) (ec45655_2140_1_131 p))

private theorem ec45655_2140_1_1661 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 65535)) ec45655_2140_1_850) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_850 Bool.false (nat_lit 65535) (ec45655_2140_1_1657 p s)

private theorem ec45655_2140_1_1664 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 2555903)) ec45655_2140_1_711) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_711 Bool.false (nat_lit 2555903) (ec45655_2140_1_1660 p s)

private theorem ec45655_2140_1_1667 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_467 p) ec45655_2140_1_35)) (Nat.add ec45655_2140_1_510 ec45655_2140_1_535) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1441 p s (ec45655_2140_1_1403 p s)

private theorem ec45655_2140_1_1668 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_507 ec45655_2140_1_565) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ ec45655_2140_1_1652 p s (ec45655_2140_1_1123 p s hs)

private theorem ec45655_2140_1_1669 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_821 ec45655_2140_1_746) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1285 p s (ec45655_2140_1_1581 p s)

private theorem ec45655_2140_1_1670 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (ec45655_2140_1_560 p) ec45655_2140_1_504 → @Eq Real (ec45655_2140_1_560 p) (ec45655_2140_1_488 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_709 ec45655_2140_1_504) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1035 p s (ec45655_2140_1_488 p) (ec45655_2140_1_560 p) ec45655_2140_1_709 ec45655_2140_1_504 (ec45655_2140_1_1667 p s)

private theorem ec45655_2140_1_1671 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 65535)) ec45655_2140_1_716) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_716 Bool.false (nat_lit 65535) (ec45655_2140_1_1668 p s hs)

private theorem ec45655_2140_1_1673 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_966 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_909 ec45655_2140_1_966) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_909 ec45655_2140_1_966 Bool.false Bool.false (ec45655_2140_1_1669 p s)

private theorem ec45655_2140_1_1675 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_842 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_721 ec45655_2140_1_842) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_721 ec45655_2140_1_842 Bool.false Bool.false (ec45655_2140_1_1671 p s hs)

private theorem ec45655_2140_1_1678 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real ec45655_2140_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2140_1_74 ec45655_2140_1_34) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_776 ec45655_2140_1_533) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1466 p s (ec45655_2140_1_1405 p s)

private theorem ec45655_2140_1_1679 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_776 ec45655_2140_1_533) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1678 p s (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec45655_2140_1_1682 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 2621439)) ec45655_2140_1_849) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_849 Bool.false (nat_lit 2621439) (ec45655_2140_1_1679 p s)

private theorem ec45655_2140_1_1684 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real ec45655_2140_1_35 ec45655_2140_1_48 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_471 ec45655_2140_1_538) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1514 p s (ec45655_2140_1_1401 p s)

private theorem ec45655_2140_1_1685 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_471 ec45655_2140_1_538) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1684 p s ec45655_2140_1_13

private theorem ec45655_2140_1_1686 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real ec45655_2140_1_37 ec45655_2140_1_179 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_771 ec45655_2140_1_521) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1492 p s (ec45655_2140_1_1423 p s)

private theorem ec45655_2140_1_1687 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_771 ec45655_2140_1_521) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1686 p s ec45655_2140_1_197

private theorem ec45655_2140_1_1688 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 65535)) ec45655_2140_1_699) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_699 Bool.false (nat_lit 65535) (ec45655_2140_1_1685 p s)

private theorem ec45655_2140_1_1689 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real ec45655_2140_1_168 ec45655_2140_1_37 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_519 ec45655_2140_1_474) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1427 p s (ec45655_2140_1_1484 p s)

private theorem ec45655_2140_1_1690 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_519 ec45655_2140_1_474) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1689 p s ec45655_2140_1_232

private theorem ec45655_2140_1_1691 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 1280442367)) ec45655_2140_1_844) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_844 Bool.false (nat_lit 1280442367) (ec45655_2140_1_1687 p s)

private theorem ec45655_2140_1_1692 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_780 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_702 ec45655_2140_1_780) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_702 ec45655_2140_1_780 Bool.false Bool.false (ec45655_2140_1_1688 p s)

private theorem ec45655_2140_1_1693 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (ec45655_2140_1_344 p s) ec45655_2140_1_81 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_526 ec45655_2140_1_465) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1420 p s (ec45655_2140_1_1503 p s)

private theorem ec45655_2140_1_1694 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 1280442367)) ec45655_2140_1_694) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_694 Bool.false (nat_lit 1280442367) (ec45655_2140_1_1690 p s)

private theorem ec45655_2140_1_1695 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec45655_2140_1_1028 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_344 p s) ec45655_2140_1_134) (Nat.add ec45655_2140_1_525 ec45655_2140_1_469) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1421 p s (ec45655_2140_1_1511 p s)

private theorem ec45655_2140_1_1696 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_851 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_845 ec45655_2140_1_851) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_845 ec45655_2140_1_851 Bool.false Bool.false (ec45655_2140_1_1691 p s)

private theorem ec45655_2140_1_1698 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_936 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_698 ec45655_2140_1_936) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_698 ec45655_2140_1_936 Bool.false Bool.false (ec45655_2140_1_1694 p s)

private theorem ec45655_2140_1_1699 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → ∀ (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_770 ec45655_2140_1_871) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) (s : Real) ↦ ec45655_2140_1_1396 p u l i hi hi' s (ec45655_2140_1_1556 p u l i s)

private theorem ec45655_2140_1_1701 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → ∀ (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) ec45655_2140_1_978 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add ec45655_2140_1_930 ec45655_2140_1_978) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) (s : Real) ↦ ec45655_2140_1_954 p u l i s ec45655_2140_1_930 ec45655_2140_1_978 Bool.true Bool.false (ec45655_2140_1_1699 p u l i hi hi' s)

private theorem ec45655_2140_1_1709 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real ec45655_2140_1_255 ec45655_2140_1_81 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_463 ec45655_2140_1_493) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1513 p s (ec45655_2140_1_1465 p s)

private theorem ec45655_2140_1_1710 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_463 ec45655_2140_1_493) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1709 p s ec45655_2140_1_313

private theorem ec45655_2140_1_1713 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 25534445055)) ec45655_2140_1_685) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_685 Bool.false (nat_lit 25534445055) (ec45655_2140_1_1710 p s)

private theorem ec45655_2140_1_1715 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_712 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_689 ec45655_2140_1_712) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_689 ec45655_2140_1_712 Bool.false Bool.false (ec45655_2140_1_1713 p s)

private theorem ec45655_2140_1_1716 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real (ec45655_2140_1_350 p s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_322 p) (ec45655_2140_1_0 s)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_738 ec45655_2140_1_547) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1603 p s (ec45655_2140_1_1384 p s)

private theorem ec45655_2140_1_1719 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real (ec45655_2140_1_320 p) (ec45655_2140_1_128 p ec45655_2140_1_30) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_760 ec45655_2140_1_500) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1536 p s (ec45655_2140_1_1456 p s)

private theorem ec45655_2140_1_1720 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_760 ec45655_2140_1_500) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1719 p s ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec45655_2140_1_311 p) (ec45655_2140_1_53 p) Bool.false (nat_lit 1000) (nat_lit 1) (ec45655_2140_1_297 p) ((by decide +kernel))).1 (ec45655_2140_1_975 p))

private theorem ec45655_2140_1_1723 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 2621439)) ec45655_2140_1_836) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_836 Bool.false (nat_lit 2621439) (ec45655_2140_1_1720 p s)

private theorem ec45655_2140_1_1731 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_881 ec45655_2140_1_870) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1434 p s (ec45655_2140_1_1595 p s)

private theorem ec45655_2140_1_1733 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_738 ec45655_2140_1_547) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ ec45655_2140_1_1716 p s (ec45655_2140_1_1160 p s hs)

private theorem ec45655_2140_1_1736 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 65535)) ec45655_2140_1_838) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_838 Bool.false (nat_lit 65535) (ec45655_2140_1_1733 p s hs)

private theorem ec45655_2140_1_1737 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_961 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_959 ec45655_2140_1_961) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_959 ec45655_2140_1_961 Bool.false Bool.false (ec45655_2140_1_1731 p s)

private theorem ec45655_2140_1_1741 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_786 ec45655_2140_1_735) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1459 p s (ec45655_2140_1_1605 p s)

private theorem ec45655_2140_1_1749 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_761 ec45655_2140_1_772) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1588 p s (ec45655_2140_1_1512 p s)

private theorem ec45655_2140_1_1751 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_784 ec45655_2140_1_736) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1469 p s (ec45655_2140_1_1621 p s)

private theorem ec45655_2140_1_1753 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_754 ec45655_2140_1_765) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1559 p s (ec45655_2140_1_1555 p s)

private theorem ec45655_2140_1_1754 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_942 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_899 ec45655_2140_1_942) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_899 ec45655_2140_1_942 Bool.false Bool.false (ec45655_2140_1_1751 p s)

private theorem ec45655_2140_1_1759 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @Eq Real (ec45655_2140_1_560 p) (ec45655_2140_1_488 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_709 ec45655_2140_1_504) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1670 p s (ec45655_2140_1_1444 p s)

private theorem ec45655_2140_1_1763 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_709 ec45655_2140_1_504) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1759 p s (ec45655_2140_1_1097 p)

private theorem ec45655_2140_1_1764 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec45655_2140_1_350 p s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_344 p s) ec45655_2140_1_134) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_551 ec45655_2140_1_695) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1400 p s (ec45655_2140_1_1695 p s)

private theorem ec45655_2140_1_1767 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.mul (Nat.succ (nat_lit 65535)) ec45655_2140_1_814) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1036 p s ec45655_2140_1_814 Bool.false (nat_lit 65535) (ec45655_2140_1_1763 p s)

private theorem ec45655_2140_1_1768 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_764 ec45655_2140_1_732) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1580 p s (ec45655_2140_1_1629 p s)

private theorem ec45655_2140_1_1771 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_912 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_819 ec45655_2140_1_912) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_819 ec45655_2140_1_912 Bool.false Bool.false (ec45655_2140_1_1767 p s)

private theorem ec45655_2140_1_1772 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_904 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_895 ec45655_2140_1_904) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_895 ec45655_2140_1_904 Bool.false Bool.false (ec45655_2140_1_1768 p s)

private theorem ec45655_2140_1_1774 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_551 ec45655_2140_1_695) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ ec45655_2140_1_1764 p s ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec45655_2140_1_344 p s)).2.1 ((ec45655_2140_1_333 p s).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec45655_2140_1_213 p) ec45655_2140_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 20))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_554 p) s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec45655_2140_1_49 (ec45655_2140_1_710 p) ec45655_2140_1_296 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_554 p) (nat_lit 0) ec45655_2140_1_146 (ec45655_2140_1_719 p) (ec45655_2140_1_922 p) (nat_lit 3) ((by decide +kernel)) Bool.false (ec45655_2140_1_762 p Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec45655_2140_1_714 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_464 p) (nat_lit 0) ec45655_2140_1_120 (ec45655_2140_1_718 p) (ec45655_2140_1_965 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_424 p) (ec45655_2140_1_464 p) ((ec45655_2140_1_421 p).2.2.1 ((ec45655_2140_1_392 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 44) ec45655_2140_1_63 (ec45655_2140_1_327 p) ec45655_2140_1_312 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_249 p) (nat_lit 0) ec45655_2140_1_151 (ec45655_2140_1_368 p) (ec45655_2140_1_616 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec45655_2140_1_483 p Bool.false Bool.false (ec45655_2140_1_400 p Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec45655_2140_1_356 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec45655_2140_1_53 p) (nat_lit 0) ec45655_2140_1_93 (ec45655_2140_1_367 p) (ec45655_2140_1_703 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)).1)) (ec45655_2140_1_910 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec45655_2140_1_265 p)).1)) (ec45655_2140_1_854 p))) (ec45655_2140_1_1052 p))) hs)))

private theorem ec45655_2140_1_1781 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_702 ec45655_2140_1_780) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1692 p s (ec45655_2140_1_1473 p s)

private theorem ec45655_2140_1_1784 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_901 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_890 ec45655_2140_1_901) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_890 ec45655_2140_1_901 Bool.false Bool.false (ec45655_2140_1_1781 p s)

private theorem ec45655_2140_1_1793 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_726 ec45655_2140_1_853) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1644 p s (ec45655_2140_1_1661 p s)

private theorem ec45655_2140_1_1794 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_933 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_917 ec45655_2140_1_933) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_917 ec45655_2140_1_933 Bool.false Bool.true (ec45655_2140_1_1793 p s)

private theorem ec45655_2140_1_1795 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_876 ec45655_2140_1_837) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1510 p s (ec45655_2140_1_1723 p s)

private theorem ec45655_2140_1_1806 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_689 ec45655_2140_1_712) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1715 p s (ec45655_2140_1_1664 p s)

private theorem ec45655_2140_1_1808 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_845 ec45655_2140_1_851) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1696 p s (ec45655_2140_1_1682 p s)

private theorem ec45655_2140_1_1811 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_937 ec45655_2140_1_897) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1610 p s (ec45655_2140_1_1753 p s)

private theorem ec45655_2140_1_1813 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_1003 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_988 ec45655_2140_1_1003) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_988 ec45655_2140_1_1003 Bool.false Bool.false (ec45655_2140_1_1811 p s)

private theorem ec45655_2140_1_1815 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_721 ec45655_2140_1_842) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ ec45655_2140_1_1675 p s hs (ec45655_2140_1_1736 p s hs)

private theorem ec45655_2140_1_1823 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_867 ec45655_2140_1_813) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ ec45655_2140_1_1648 p s (ec45655_2140_1_1774 p s hs)

private theorem ec45655_2140_1_1827 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) (k l_1 : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) l_1 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_951 p u l i s) (Nat.add k l_1) (Bool.or s_1 t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ ec45655_2140_1_954 p u l i s

private theorem ec45655_2140_1_1828 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → ∀ (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → Not (ec45655_2140_1_11 (ec45655_2140_1_581 p u i) (ec45655_2140_1_147 l s)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) (h : Not (ec45655_2140_1_11 (ec45655_2140_1_581 p u i) (ec45655_2140_1_147 l s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s) (Nat.add ec45655_2140_1_930 ec45655_2140_1_978) (ec45655_2140_1_1701 p u l i hi hi' s (ec45655_2140_1_1523 p u l i s hs (ec45655_2140_1_1827 p u l i s ec45655_2140_1_807 ec45655_2140_1_847 Bool.false Bool.false (ec45655_2140_1_1827 p u l i s ec45655_2140_1_543 ec45655_2140_1_697 Bool.false Bool.false (ec45655_2140_1_1219 p u l i s (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec45655_2140_1_1826 l s) (ec45655_2140_1_586 p u i) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (ec45655_2140_1_581 p u i) (ec45655_2140_1_1826 l s) h) (ec45655_2140_1_1150 p u l i hi hi' s hs))) (ec45655_2140_1_1281 p u l i hi hi' s hs)) (ec45655_2140_1_1392 p u l i hi hi' s)))) ((by decide +kernel))

private theorem ec45655_2140_1_1829 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → ∀ (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → ec45655_2140_1_11 (ec45655_2140_1_581 p u i) (ec45655_2140_1_147 l s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ @Classical.byContradiction (ec45655_2140_1_11 (ec45655_2140_1_581 p u i) (ec45655_2140_1_147 l s)) (ec45655_2140_1_1828 p u l i hi hi' s hs)

private theorem ec45655_2140_1_1830 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → ∀ (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → And (ec45655_2140_1_11 (ec45655_2140_1_147 l s) (ec45655_2140_1_626 p u i)) (ec45655_2140_1_11 ec45655_2140_1_81 (ec45655_2140_1_344 p s)) → And (ec45655_2140_1_11 (ec45655_2140_1_581 p u i) (ec45655_2140_1_147 l s)) (And (ec45655_2140_1_11 (ec45655_2140_1_147 l s) (ec45655_2140_1_626 p u i)) (ec45655_2140_1_11 ec45655_2140_1_81 (ec45655_2140_1_344 p s))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ @And.intro (ec45655_2140_1_11 (ec45655_2140_1_581 p u i) (ec45655_2140_1_147 l s)) (And (ec45655_2140_1_11 (ec45655_2140_1_147 l s) (ec45655_2140_1_626 p u i)) (ec45655_2140_1_11 ec45655_2140_1_81 (ec45655_2140_1_344 p s))) (ec45655_2140_1_1829 p u l i hi hi' s hs)

private theorem ec45655_2140_1_1833 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_895 ec45655_2140_1_904) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1772 p s (ec45655_2140_1_1749 p s)

private theorem ec45655_2140_1_1834 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_890 ec45655_2140_1_901) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1784 p s (ec45655_2140_1_1741 p s)

private theorem ec45655_2140_1_1837 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_991 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_968 ec45655_2140_1_991) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_968 ec45655_2140_1_991 Bool.false Bool.false (ec45655_2140_1_1834 p s)

private theorem ec45655_2140_1_1840 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_899 ec45655_2140_1_942) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1754 p s (ec45655_2140_1_1795 p s)

private theorem ec45655_2140_1_1841 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_698 ec45655_2140_1_936) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1698 p s (ec45655_2140_1_1808 p s)

private theorem ec45655_2140_1_1847 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_819 ec45655_2140_1_912) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ ec45655_2140_1_1771 p s (ec45655_2140_1_1815 p s hs)

private theorem ec45655_2140_1_1850 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_909 ec45655_2140_1_966) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1673 p s (ec45655_2140_1_1841 p s)

private theorem ec45655_2140_1_1852 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_917 ec45655_2140_1_933) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ ec45655_2140_1_1794 p s (ec45655_2140_1_1823 p s hs)

private theorem ec45655_2140_1_1853 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_1011 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_995 ec45655_2140_1_1011) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_995 ec45655_2140_1_1011 Bool.true Bool.false (ec45655_2140_1_1852 p s hs)

private theorem ec45655_2140_1_1854 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_959 ec45655_2140_1_961) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ ec45655_2140_1_1737 p s (ec45655_2140_1_1847 p s hs)

private theorem ec45655_2140_1_1859 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_968 ec45655_2140_1_991) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1837 p s (ec45655_2140_1_1840 p s)

private theorem ec45655_2140_1_1860 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) ec45655_2140_1_1077 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_1026 ec45655_2140_1_1077) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s ec45655_2140_1_1026 ec45655_2140_1_1077 Bool.false Bool.true (ec45655_2140_1_1859 p s)

private theorem ec45655_2140_1_1862 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_988 ec45655_2140_1_1003) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1813 p s (ec45655_2140_1_1850 p s)

private theorem ec45655_2140_1_1867 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_995 ec45655_2140_1_1011) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ ec45655_2140_1_1853 p s hs (ec45655_2140_1_1854 p s hs)

private theorem ec45655_2140_1_1870 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add ec45655_2140_1_1026 ec45655_2140_1_1077) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ ec45655_2140_1_1860 p s (ec45655_2140_1_1867 p s hs)

private theorem ec45655_2140_1_1873 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec45655_2140_1_1028 p s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_1040 p s

private theorem ec45655_2140_1_1874 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → Not (ec45655_2140_1_11 ec45655_2140_1_81 (ec45655_2140_1_344 p s)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) (h : Not (ec45655_2140_1_11 ec45655_2140_1_81 (ec45655_2140_1_344 p s))) ↦ ec45655_2140_1_1110 p s (ec45655_2140_1_1112 p s (ec45655_2140_1_1873 p s ec45655_2140_1_1008 ec45655_2140_1_1055 Bool.true Bool.false (ec45655_2140_1_1873 p s ec45655_2140_1_925 ec45655_2140_1_971 Bool.true Bool.false (ec45655_2140_1_1873 p s ec45655_2140_1_785 ec45655_2140_1_859 Bool.true Bool.false (ec45655_2140_1_1873 p s ec45655_2140_1_692 ec45655_2140_1_478 Bool.false Bool.true (ec45655_2140_1_1693 p s (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt ec45655_2140_1_81 (ec45655_2140_1_344 p s) h)) (ec45655_2140_1_1525 p s)) (ec45655_2140_1_1806 p s)) (ec45655_2140_1_1833 p s)) (ec45655_2140_1_1862 p s)) (ec45655_2140_1_1870 p s hs)) ((by decide +kernel))

private theorem ec45655_2140_1_1875 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → ec45655_2140_1_11 ec45655_2140_1_81 (ec45655_2140_1_344 p s) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) ↦ @Classical.byContradiction (ec45655_2140_1_11 ec45655_2140_1_81 (ec45655_2140_1_344 p s)) (ec45655_2140_1_1874 p s hs)

private theorem ec45655_2140_1_1881 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → ∀ (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → @LE.le Real Real.instLE s (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.b p)) → And (ec45655_2140_1_11 (ec45655_2140_1_147 l s) (ec45655_2140_1_626 p u i)) (ec45655_2140_1_11 ec45655_2140_1_81 (ec45655_2140_1_344 p s)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (hi : @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l) (hi' : @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i))) (s : Real) (hs : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s) (hs' : @LE.le Real Real.instLE s (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.b p))) ↦ ec45655_2140_1_1880_q846 p u l i hi hi' s hs hs' (ec45655_2140_1_1875 p s hs)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- (a:band), including enough horizontal speed to reach past the gap. -/
theorem exists_good_freq_q846_oai {u : ℝ} (hu : 0 < u) (hu' : u ≤ p.m) {l : ℝ}
    (hl : 1 / u ≤ l) (hl' : l ≤ u) :
    ∃ i : Fin p.B, ∀ s : ℝ, p.a / 4 ≤ s → s ≤ 8 * p.b →
      freq p u i < l * s ∧ l * s < p.q * freq p u i ∧ 1 < p.V * s := by
  obtain ⟨i, hi, hi'⟩ := exists_chunk p hu hu' hl hl'
  refine ⟨i, fun s hs hs' => ?_⟩
  exact (ec45655_2140_1_1830 p u l i hi hi' s hs (ec45655_2140_1_1881 p u l i hi hi' s hs hs'))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.exists_good_freq_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.exists_good_freq_q846_oai
