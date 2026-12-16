-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.eventually_size_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:03:02.732134+00:00
-- url     : https://prove2.me/submissions/cea10a12-e0f8-441b-9540-9f60e13767f0

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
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
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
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
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a0.hex_31.Def_OAIQ846ER021
import Definitions.hex_74.hex_16.Def_OAIQ846ER026
import Definitions.hex_86.hex_0c.Def_OAIQ846ER027
import Theorems.hex_11.hex_96.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Upgrade_slack_ok_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Scale
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instDecidableLow _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFinite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regular scales

Data and asymptotic parameter in the finite comparison, following Definition a:regular
with some harmless adjustments:

* Use integer powers rather than repeatedly handling floors and real powers. Our `J`
  is large (`≥100000`), fixed. `b` is the *integer* quantity corresponding to `m^ξ` (not
  the variable for log-period in Theorem a:oneinterval). We take `m=b^J`, `X=m^2 b^100`.
  Thus we are tuning the exponents to `δ=25/(J+50)` and `ξ=1/J` rather than `ξ=δ/1000`.
  There is still plenty of slack: e.g. `m^(2+60ξ) / X = b^(-40)`.
* Drop some unused regularity conditions on the bands (such as lower bounds on lengths
  of gaps). Allow the intervals making up bands to touch. Fix the buffer and interval
  count exponents to 100.
* Use a filter for the asymptotics rather than passing everywhere to sequences.

This file also defines `BandExcess` for arbitrary prime weights; for the weights from
an inverse Frobenius, see `Scale.Excess`.
-/

section
noncomputable section

open Filter Real Set

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace Scale

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

lemma m_pos : 0 < s.m := s.b_pos.trans_le s.b_le_m

lemma tendsto_b : Tendsto b (large q P) atTop := tendsto_comap

lemma tendsto_m : Tendsto m (large q P) atTop :=
  tendsto_atTop_mono b_le_m tendsto_b

lemma tendsto_m_real : Tendsto (fun s ↦ (s.m : ℝ)) (large q P) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_m

end Scale

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_DigitIndex
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Digit index and precision

Scales use the integer parameter `b` in place of `m^ξ`, so no rounding
is needed for `N`. Precision and test depth as in a:digitprecision.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes

variable {q : ℕ} {sa : ScaleParams}

namespace Digit

variable {s : Scale q sa}

variable (d : Digit s)

lemma r_low (h : d.low) : d.r = (s.m : ℝ) ^ 5 :=
  ite_eq_left h

lemma r_high (h : ¬ d.low) : d.r = s.N - (d.j : ℝ) + Real.log s.m :=
  ite_eq_right h

lemma r_lower : 1 + Real.log s.m ≤ d.r := by
  by_cases h : d.low
  · rw [d.r_low h]
    have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
    calc
      _ ≤ (s.m : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm)]
      _ ≤ _ := le_self_pow₀ hm (by decide)
  · rw [d.r_high h]
    exact add_le_add_left
      (le_sub_iff_add_le.mpr (by rw [add_comm]; exact_mod_cast d.lt))
      _

lemma R_lower : (1 + Real.log s.m) ^ 20 ≤ d.R := by
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hm)) d.r_lower _

end Digit
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

local infixl:65 " +ₗ " => RealTerm.add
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

theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..
theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..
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

theorem wideHead (x : ℝ) (h : Wide b t n x) : t < x := by
  cases n <;> unfold Wide at h
  · exact h
  · exact h.1

theorem wideTail (x : ℝ) (h : Wide b t (n + 1) x) : Wide b t n (Rules.L b x) := by
  rw [Wide] at h
  exact h.2

theorem costSpecs (t : ℝ) (n : ℕ) (x : ℝ) (h : costOf n x ≤ t) :
    RealTerm.scale n x ≤ t ∧ RealTerm.scale n (RealTerm.neg x) ≤ t := by
  refine ⟨(le_abs_self _).trans h, ?_⟩
  rw [RealTerm.scale, RealTerm.neg, mul_neg]
  exact (neg_le_abs _).trans h

theorem envelopeLeft (t x y : ℝ) (h : envelope x y ≤ t) : x ≤ t :=
  (le_max_left x y).trans h
theorem envelopeRight (t x y : ℝ) (h : envelope x y ≤ t) : y ≤ t :=
  (le_max_right x y).trans h

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

theorem reflex (a : ℝ) : a ≤ a := le_refl _

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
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
-- module Solutions.OAIQ846ER.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working at a generic point

Shared tactic to organize asymptotic arguments in the project. Think
of it as `filter_upwards` with deferred choice of the filter sets,
or a little bit like working in a nonstandard extension (but **everything here
is just a finite intersection of filter sets**).

Use `generic_point i => ...` to prove a goal `∀ᶠ i in L, P i`. It introduces
`i`; continue proving `P i`. Later in the block, to use an eventual fact
`h : ∀ᶠ i in L, Q i` from the outer context:

* `have hi := event_here i h` gives `hi : Q i`.
* Alternatively use tactic `it_suffices_eventually i` on goal `Q i`; continue
  proving `∀ᶠ i in L, Q i` in the **outer** context.

Example (also import Mathlib.Order.Filter.AtTopBot.Basic):

```
open Filter

example : ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, 1 ≤ j := by
  generic_point i =>
    generic_point j =>
      have hi := event_here i (eventually_ge_atTop 1)
      apply hi.trans
      it_suffices_eventually j
      exact eventually_ge_atTop i
```

## Usage details

* `generic_point i` focuses. Finish inside its block. Can nest.
* `event_here i (...)`: term in parentheses **elaborated back in the
  outer context**, where you started `generic_point i`. So beware
  shadowed names. Syntax like `event_here i h` for an identifier.
  Doesn't propagate expected type to the argument in general; make
  sure the event term can be elaborated.
* Use with a goal syntactically `∀ᶠ` and no unsolved metavariables;
  similarly for eventual facts. (Use `show` / `change` as necessary.)
* Calls must be in the active `generic_point` scope, with a local context
  extending the one it introduced. E.g., **avoid cases/revert/subst/clearing
  on the pre-block variables** (can break dependency/access). Prefer
  destructuring them before starting. Usually fine to do cases on variables
  introduced later. Don't rely on elaborate combinations with tactics
  that transform the local context.
* **Bind the result before passing to other tactics.** E.g.:
  `have hi := event_here i h; simp only [hi]`, **not** `simp only [event_here i h]`.
  As with anything assigning existing metavariables, don't use inside
  arguments to tactics which may postpone, use temporary metavariable state,
  discard assignments, etc. E.g. the second form with `simp` can cause kernel
  errors (`simp` elaborates lemmas in temporary state and can discard
  assignments needed to typecheck them). Likewise don't use
  `it_suffices_eventually` (or automation using this API) inside such arguments.
* Slot count: by default 64 calls for the given generic point; can set
  with e.g. `generic_point 128 i => ...`.
* If other trouble interacting with tactics, try moving calls earlier.
  Ultimately you can always use `filter_upwards` explicitly.

## Implementation

Improvement on proving many local estimates as lemmas just to thread
them through `filter_upwards` at the beginning. This tactic works by
preallocating a pool of holes (metavariables for events, i.e., sets
bundled with proofs of filter membership) and doing a `filter_upwards` with
their intersection. Inside the block, we have a local proof (marked
implementation detail) of membership of `i` in that event. To
`event_here` one of our events we assign a free slot and project.
The metavariable mechanism checks scope, plus of course kernel
checking of final proofs.

Storage: balanced binary tree of slots; left child of root is a reserved
slot used for querying the outer scope. Internal tactics inspect this tree to
find the scope and to locate free slots. See `getGenericPoints`,
`Generic.inOuterCtx`, `Generic.takeEvent`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.GenericPoint

section

open Filter

universe u

namespace Internal

section

variable {α : Type u} {l : Filter α}

/-- The entry point rule. -/
theorem enter {p : α → Prop} (events : Event l)
    (proof : ∀ i, At events i → p i) : l.Eventually p :=
  events.proof.mono fun i hi => proof i ⟨hi⟩

/-- Like `id`. Keeps the event input syntactically in the returned proof term
(e.g. for metavariable collection). -/
theorem here {p : α → Prop} (_ : l.Eventually p) (i : α) (h : p i) : p i :=
  h

end

end Internal


end

end OAI.NumberTheory.Transcendence.Shared.GenericPoint
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Upgrade_Sizing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sizing calculations for upgrading high digits

For fixed exponent `C`, the seeds have some polynomial bounds (with respect to `m`, or
even its log). Also we want a polynomial bound (possibly larger exponent `D`) on
various quantities in the final digit. Here we introduce a parameter `B`, used as the
slack parameter in the jobs. We can take it to be a sufficiently high power of log m.
In particular:

* m^C ≤ exp B, and the jobs can afford a total birth error within the high-precision
  budget.
* q-adic depth `r` * slots (both determined by B and other parameters) fits in j.
* Using a correction small on the scale of a job (`Job.widthGoal`), then scaling,
  yields a log width less than the digit-index scale by a margin of many log B and even of B.

Many growth estimates use the `scl` tactic.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open NumberField Primes Real

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

private theorem ec11169_2560_1_52 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec11169_2560_1_53 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false

private theorem ec11169_2560_1_77 :
    ∀ (C : Nat), @Eq Real (ec11169_2560_1_51 C) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2560_1_51 C) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec11169_2560_1_51 C)

private theorem ec11169_2560_1_88 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec11169_2560_1_52 (nat_lit 0)

private theorem ec11169_2560_1_99 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec11169_2560_1_88 (nat_lit 64)

private theorem ec11169_2560_1_117 :
    ∀ (C : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) C ec11169_2560_1_85)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast C) (@Nat.cast Real Real.instNatCast ec11169_2560_1_85)) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add C ec11169_2560_1_85

private theorem ec11169_2560_1_232 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec11169_2560_1_158 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec11169_2560_1_158 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec11169_2560_1_158

private theorem ec11169_2560_1_362 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_184 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec11169_2560_1_184 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec11169_2560_1_364 :
    @LE.le Real Real.instLE ec11169_2560_1_184 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec11169_2560_1_184 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec11169_2560_1_465 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec11169_2560_1_46 ec11169_2560_1_355 ec11169_2560_1_46 ec11169_2560_1_355 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4) ec11169_2560_1_46 ec11169_2560_1_355

private theorem ec11169_2560_1_481 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_2560_1_470 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2560_1_470

private theorem ec11169_2560_1_512 :
    ∀ (C : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec11169_2560_1_58 (ec11169_2560_1_378 C))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec11169_2560_1_58) (@Nat.cast Real Real.instNatCast (ec11169_2560_1_378 C))) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec11169_2560_1_58 (ec11169_2560_1_378 C)

private theorem ec11169_2560_1_555 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec11169_2560_1_193) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec11169_2560_1_98)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec11169_2560_1_193 ec11169_2560_1_98 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec11169_2560_1_85)

private theorem ec11169_2560_1_591 :
    ∀ (C : Nat), @Eq Real (ec11169_2560_1_586 C) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2560_1_586 C) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec11169_2560_1_586 C)

private theorem ec11169_2560_1_680 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec11169_2560_1_76 ec11169_2560_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec11169_2560_1_76 ec11169_2560_1_641) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec11169_2560_1_76 ec11169_2560_1_641

private theorem ec11169_2560_1_683 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec11169_2560_1_80 ec11169_2560_1_634 ec11169_2560_1_80 ec11169_2560_1_634 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec11169_2560_1_80 ec11169_2560_1_634

private theorem ec11169_2560_1_684 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec11169_2560_1_76 ec11169_2560_1_641 ec11169_2560_1_76 ec11169_2560_1_641 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec11169_2560_1_76 ec11169_2560_1_641

private theorem ec11169_2560_1_685 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec11169_2560_1_80 ec11169_2560_1_634 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec11169_2560_1_80 ec11169_2560_1_634) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec11169_2560_1_80 ec11169_2560_1_634

private theorem ec11169_2560_1_686 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec11169_2560_1_80 ec11169_2560_1_634 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec11169_2560_1_80 ec11169_2560_1_634) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec11169_2560_1_80 ec11169_2560_1_634

private theorem ec11169_2560_1_688 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec11169_2560_1_76 ec11169_2560_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec11169_2560_1_76 ec11169_2560_1_641) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec11169_2560_1_76 ec11169_2560_1_641

private theorem ec11169_2560_1_694 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_2560_1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_2560_1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2560_1_689

private theorem ec11169_2560_1_697 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_2560_1_689 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec11169_2560_1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec11169_2560_1_689

private theorem ec11169_2560_1_780 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2560_1_229 (ec11169_2560_1_754 C) ec11169_2560_1_229 (ec11169_2560_1_754 C) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec11169_2560_1_229 (ec11169_2560_1_754 C)

private theorem ec11169_2560_1_782 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2560_1_229 (ec11169_2560_1_754 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2560_1_229 (ec11169_2560_1_754 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_229 d) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec11169_2560_1_229 (ec11169_2560_1_754 C)

private theorem ec11169_2560_1_783 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2560_1_229 (ec11169_2560_1_754 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2560_1_229 (ec11169_2560_1_754 C) d t :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec11169_2560_1_229 (ec11169_2560_1_754 C)

private theorem ec11169_2560_1_784 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2560_1_229 (ec11169_2560_1_754 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2560_1_229 (ec11169_2560_1_754 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_229 d) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec11169_2560_1_229 (ec11169_2560_1_754 C)

private theorem ec11169_2560_1_787 :
    ∀ (C : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_781 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_781 C) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_781 C) (Nat.add k l) Bool.false :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2560_1_781 C)

private theorem ec11169_2560_1_788 :
    ∀ (C k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_781 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_781 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_781 C) (Nat.add k l) (Bool.or s t) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_781 C)

private theorem ec11169_2560_1_798 :
    ∀ (c : Real) (C : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec11169_2560_1_797 c C) → @LE.le Real Real.instLE y (ec11169_2560_1_797 c C) :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec11169_2560_1_797 c C)

private theorem ec11169_2560_1_799 :
    ∀ (c : Real) (C : Nat), @LE.le Real Real.instLE (ec11169_2560_1_797 c C) (ec11169_2560_1_797 c C) :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec11169_2560_1_797 c C)

private theorem ec11169_2560_1_801 :
    ∀ (c : Real) (C : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec11169_2560_1_797 c C) → @LE.le Real Real.instLE x (ec11169_2560_1_797 c C) :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec11169_2560_1_797 c C)

private theorem ec11169_2560_1_802 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec11169_2560_1_119 (ec11169_2560_1_778 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec11169_2560_1_119 (ec11169_2560_1_778 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_119 d) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 804) ec11169_2560_1_119 (ec11169_2560_1_778 C)

private theorem ec11169_2560_1_803 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec11169_2560_1_119 (ec11169_2560_1_778 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec11169_2560_1_119 (ec11169_2560_1_778 C) d t :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 804) ec11169_2560_1_119 (ec11169_2560_1_778 C)

private theorem ec11169_2560_1_804 :
    ∀ (c : Real) (C n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2560_1_797 c C) n x → @LT.lt Real Real.instLT (ec11169_2560_1_797 c C) x :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec11169_2560_1_797 c C)

private theorem ec11169_2560_1_805 :
    ∀ (c : Real) (C : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec11169_2560_1_797 c C) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec11169_2560_1_797 c C)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec11169_2560_1_797 c C)) :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec11169_2560_1_797 c C) (nat_lit 1048576)

private theorem ec11169_2560_1_806 :
    ∀ (c : Real) (C n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2560_1_797 c C) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2560_1_797 c C) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec11169_2560_1_797 c C)

private theorem ec11169_2560_1_807 :
    ∀ (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec11169_2560_1_119 (ec11169_2560_1_778 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec11169_2560_1_119 (ec11169_2560_1_778 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_119 d) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 804) ec11169_2560_1_119 (ec11169_2560_1_778 C)

private theorem ec11169_2560_1_808 :
    ∀ (c : Real) (C : Nat) (c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_797 c C) → @LT.lt Real Real.instLT (ec11169_2560_1_797 c C) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_797 c C)

private theorem ec11169_2560_1_809 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec11169_2560_1_119 (ec11169_2560_1_778 C) ec11169_2560_1_119 (ec11169_2560_1_778 C) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 804) ec11169_2560_1_119 (ec11169_2560_1_778 C)

private theorem ec11169_2560_1_819 :
    ∀ (C : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec11169_2560_1_607 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) (ec11169_2560_1_467 C))) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec11169_2560_1_607 C) (ec11169_2560_1_467 C) Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec11169_2560_1_150 (ec11169_2560_1_467 C) Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec11169_2560_1_58))

private theorem ec11169_2560_1_837 :
    ∀ (c : Real) (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2560_1_67 (ec11169_2560_1_831 c C) ec11169_2560_1_67 (ec11169_2560_1_831 c C) :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec11169_2560_1_67 (ec11169_2560_1_831 c C)

private theorem ec11169_2560_1_840 :
    ∀ (c : Real) (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2560_1_67 (ec11169_2560_1_831 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2560_1_67 (ec11169_2560_1_831 c C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_67 d) :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec11169_2560_1_67 (ec11169_2560_1_831 c C)

private theorem ec11169_2560_1_841 :
    ∀ (c : Real) (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2560_1_67 (ec11169_2560_1_831 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2560_1_67 (ec11169_2560_1_831 c C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_67 d) :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec11169_2560_1_67 (ec11169_2560_1_831 c C)

private theorem ec11169_2560_1_874 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec11169_2560_1_76 ec11169_2560_1_641 ec11169_2560_1_45 ec11169_2560_1_323 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec11169_2560_1_76 ec11169_2560_1_641 ec11169_2560_1_45 ec11169_2560_1_529 ec11169_2560_1_323 ec11169_2560_1_684

private theorem ec11169_2560_1_875 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec11169_2560_1_80 ec11169_2560_1_634 ec11169_2560_1_0 ec11169_2560_1_306 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec11169_2560_1_80 ec11169_2560_1_634 ec11169_2560_1_0 ec11169_2560_1_529 ec11169_2560_1_306 ec11169_2560_1_683

private theorem ec11169_2560_1_884 :
    ∀ (c : Real) (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 423624708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 423624708) ec11169_2560_1_143 (ec11169_2560_1_878 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 423624708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 423624708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 423624708) ec11169_2560_1_143 (ec11169_2560_1_878 c C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_143 d) :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 423624708) ec11169_2560_1_143 (ec11169_2560_1_878 c C)

private theorem ec11169_2560_1_885 :
    ∀ (c : Real) (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 423624708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 423624708) ec11169_2560_1_143 (ec11169_2560_1_878 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 423624708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 423624708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 423624708) ec11169_2560_1_143 (ec11169_2560_1_878 c C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_143 d) :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 423624708) ec11169_2560_1_143 (ec11169_2560_1_878 c C)

private theorem ec11169_2560_1_886 :
    ∀ (c : Real) (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 423624708) ec11169_2560_1_143 (ec11169_2560_1_878 c C) ec11169_2560_1_143 (ec11169_2560_1_878 c C) :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 423624708) ec11169_2560_1_143 (ec11169_2560_1_878 c C)

private theorem ec11169_2560_1_887 :
    ∀ (c : Real) (C d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 423624708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 423624708) ec11169_2560_1_143 (ec11169_2560_1_878 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 423624708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 423624708) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 423624708) ec11169_2560_1_143 (ec11169_2560_1_878 c C) d t :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 423624708) ec11169_2560_1_143 (ec11169_2560_1_878 c C)

private theorem ec11169_2560_1_890 :
    ∀ (c : Real) (C : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_888 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_888 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_888 c C)

private theorem ec11169_2560_1_891 :
    ∀ (c : Real) (C : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_888 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_888 c C) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_888 c C) (Nat.add k l) Bool.false :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2560_1_888 c C)

private theorem ec11169_2560_1_913 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2560_1_229 (ec11169_2560_1_754 C) ec11169_2560_1_149 (ec11169_2560_1_702 C) :=
  fun (C : Nat) ↦ ec11169_2560_1_783 C ec11169_2560_1_149 (ec11169_2560_1_51 C) (ec11169_2560_1_702 C) (ec11169_2560_1_780 C)

private theorem ec11169_2560_1_917 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec11169_2560_1_119 (ec11169_2560_1_778 C) ec11169_2560_1_81 (ec11169_2560_1_700 C) :=
  fun (C : Nat) ↦ ec11169_2560_1_803 C ec11169_2560_1_81 (ec11169_2560_1_467 C) (ec11169_2560_1_700 C) (ec11169_2560_1_809 C)

private theorem ec11169_2560_1_919 :
    ∀ (c : Real) (C : Nat), @LE.le Real Real.instLE (ec11169_2560_1_639 c C) (ec11169_2560_1_797 c C) :=
  fun (c : Real) (C : Nat) ↦ ec11169_2560_1_798 c C (ec11169_2560_1_648 C) (ec11169_2560_1_639 c C) (ec11169_2560_1_799 c C)

private theorem ec11169_2560_1_920 :
    ∀ (c : Real) (C : Nat), @LE.le Real Real.instLE (ec11169_2560_1_648 C) (ec11169_2560_1_797 c C) :=
  fun (c : Real) (C : Nat) ↦ ec11169_2560_1_801 c C (ec11169_2560_1_648 C) (ec11169_2560_1_639 c C) (ec11169_2560_1_799 c C)

private theorem ec11169_2560_1_926 :
    ∀ (c : Real) (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec11169_2560_1_67 (ec11169_2560_1_831 c C) ec11169_2560_1_8 ec11169_2560_1_302 :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec11169_2560_1_67 (ec11169_2560_1_831 c C) ec11169_2560_1_8 (ec11169_2560_1_797 c C) ec11169_2560_1_302 (ec11169_2560_1_837 c C)

private theorem ec11169_2560_1_930 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2560_1_229 (ec11169_2560_1_754 C) ec11169_2560_1_71 ec11169_2560_1_553 :=
  fun (C : Nat) ↦ ec11169_2560_1_783 C ec11169_2560_1_71 (ec11169_2560_1_467 C) ec11169_2560_1_553 (ec11169_2560_1_913 C)

private theorem ec11169_2560_1_933 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec11169_2560_1_119 (ec11169_2560_1_778 C) ec11169_2560_1_25 ec11169_2560_1_358 :=
  fun (C : Nat) ↦ ec11169_2560_1_803 C ec11169_2560_1_25 (ec11169_2560_1_607 C) ec11169_2560_1_358 (ec11169_2560_1_917 C)

private theorem ec11169_2560_1_937 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2560_1_229 (ec11169_2560_1_754 C) ec11169_2560_1_32 ec11169_2560_1_333 :=
  fun (C : Nat) ↦ ec11169_2560_1_783 C ec11169_2560_1_32 ec11169_2560_1_193 ec11169_2560_1_333 (ec11169_2560_1_930 C)

private theorem ec11169_2560_1_938 :
    ∀ (c : Real) (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 423624708) ec11169_2560_1_143 (ec11169_2560_1_878 c C) ec11169_2560_1_73 (ec11169_2560_1_829 c C) :=
  fun (c : Real) (C : Nat) ↦ ec11169_2560_1_887 c C ec11169_2560_1_73 (ec11169_2560_1_607 C) (ec11169_2560_1_829 c C) (ec11169_2560_1_886 c C)

private theorem ec11169_2560_1_940 :
    ∀ (c : Real) (C : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec11169_2560_1_586 C)) (ec11169_2560_1_797 c C) :=
  fun (c : Real) (C : Nat) ↦ (ec11169_2560_1_805 c C (ec11169_2560_1_586 C) (ec11169_2560_1_798 c C ec11169_2560_1_173 (ec11169_2560_1_599 C) (ec11169_2560_1_920 c C))).1

private theorem ec11169_2560_1_946 :
    ∀ (c : Real) (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 423624708) ec11169_2560_1_143 (ec11169_2560_1_878 c C) ec11169_2560_1_37 ec11169_2560_1_334 :=
  fun (c : Real) (C : Nat) ↦ ec11169_2560_1_887 c C ec11169_2560_1_37 (ec11169_2560_1_797 c C) ec11169_2560_1_334 (ec11169_2560_1_938 c C)

private theorem ec11169_2560_1_951 :
    @LT.lt Real Real.instLT ec11169_2560_1_538 ec11169_2560_1_197 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec11169_2560_1_76 ec11169_2560_1_641 (Nat.add ec11169_2560_1_341 ec11169_2560_1_200) ec11169_2560_1_538 ec11169_2560_1_197 (Nat.mul (nat_lit 10) ec11169_2560_1_237) (Nat.mul (nat_lit 7) ec11169_2560_1_130) (ec11169_2560_1_697 ec11169_2560_1_529 ec11169_2560_1_237 (nat_lit 10) (ec11169_2560_1_688 ec11169_2560_1_45 ec11169_2560_1_529 ec11169_2560_1_323 ec11169_2560_1_684)) (ec11169_2560_1_694 ec11169_2560_1_98 ec11169_2560_1_130 (nat_lit 7) (ec11169_2560_1_680 (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec11169_2560_1_874)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2560_1_689 ec11169_2560_1_534 ec11169_2560_1_163 ec11169_2560_1_341 ec11169_2560_1_200 (ec11169_2560_1_694 ec11169_2560_1_529 ec11169_2560_1_235 (nat_lit 100) (ec11169_2560_1_680 ec11169_2560_1_45 ec11169_2560_1_529 ec11169_2560_1_323 ec11169_2560_1_684)) (ec11169_2560_1_697 ec11169_2560_1_98 ec11169_2560_1_135 (nat_lit 70) (ec11169_2560_1_688 (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec11169_2560_1_874)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec11169_2560_1_954 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_529 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_529 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec11169_2560_1_80 ec11169_2560_1_634 (Nat.add ec11169_2560_1_363 ec11169_2560_1_527) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_529 (nat_lit 0) (ec11169_2560_1_94 ec11169_2560_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec11169_2560_1_682) (ec11169_2560_1_685 ec11169_2560_1_0 ec11169_2560_1_529 ec11169_2560_1_306 ec11169_2560_1_683) (nat_lit 99) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec11169_2560_1_682 ec11169_2560_1_363 ec11169_2560_1_527 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec11169_2560_1_682 ec11169_2560_1_203 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec11169_2560_1_682 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_98 (nat_lit 0) ec11169_2560_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec11169_2560_1_682) (ec11169_2560_1_686 (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec11169_2560_1_875) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_98 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2560_1_682 ec11169_2560_1_185 ec11169_2560_1_534 ec11169_2560_1_212 ec11169_2560_1_319 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec11169_2560_1_682 ec11169_2560_1_98 ec11169_2560_1_123 (nat_lit 69) (ec11169_2560_1_685 (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec11169_2560_1_875)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec11169_2560_1_682 ec11169_2560_1_529 ec11169_2560_1_244 (nat_lit 100) (ec11169_2560_1_686 ec11169_2560_1_0 ec11169_2560_1_529 ec11169_2560_1_306 ec11169_2560_1_683)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)))

private theorem ec11169_2560_1_955 :
    ∀ (c : Real) (C : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_797 c C) :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_797 c C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec11169_2560_1_67 (ec11169_2560_1_831 c C) (Nat.add ec11169_2560_1_359 ec11169_2560_1_506) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_797 c C) (nat_lit 0) (ec11169_2560_1_102 ec11169_2560_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_2560_1_839 c C)) (ec11169_2560_1_841 c C ec11169_2560_1_8 (ec11169_2560_1_797 c C) ec11169_2560_1_302 (ec11169_2560_1_837 c C)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_839 c C) ec11169_2560_1_359 ec11169_2560_1_506 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_839 c C) ec11169_2560_1_219 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_839 c C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_98 (nat_lit 0) ec11169_2560_1_148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2560_1_839 c C)) (ec11169_2560_1_840 c C (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec11169_2560_1_926 c C)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2560_1_839 c C) ec11169_2560_1_196 (ec11169_2560_1_797 c C) ec11169_2560_1_240 ec11169_2560_1_224 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_839 c C) ec11169_2560_1_98 ec11169_2560_1_146 (nat_lit 1048576) (ec11169_2560_1_841 c C (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec11169_2560_1_926 c C))) (ec11169_2560_1_840 c C ec11169_2560_1_8 (ec11169_2560_1_797 c C) ec11169_2560_1_302 (ec11169_2560_1_837 c C)) (ec11169_2560_1_805 c C ec11169_2560_1_98 (ec11169_2560_1_801 c C ec11169_2560_1_173 (ec11169_2560_1_599 C) (ec11169_2560_1_920 c C))).1)))

private theorem ec11169_2560_1_956 :
    ∀ (c : Real) (C : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_888 c C) (Nat.add ec11169_2560_1_588 ec11169_2560_1_573) (Bool.or Bool.false Bool.false) :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_888 c C) ec11169_2560_1_588 ec11169_2560_1_573 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_888 c C) ec11169_2560_1_564 Bool.false (nat_lit 1048575) (ec11169_2560_1_891 c C ec11169_2560_1_155 (ec11169_2560_1_607 C) ec11169_2560_1_294 ec11169_2560_1_385 (ec11169_2560_1_890 c C ec11169_2560_1_98 ec11169_2560_1_207 (nat_lit 100) (ec11169_2560_1_884 c C (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 423624708)) (ec11169_2560_1_946 c C))) (ec11169_2560_1_885 c C ec11169_2560_1_73 (ec11169_2560_1_607 C) (ec11169_2560_1_829 c C) (ec11169_2560_1_886 c C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 804) ec11169_2560_1_119 (ec11169_2560_1_778 C) (Nat.add ec11169_2560_1_571 ec11169_2560_1_572) ec11169_2560_1_155 (ec11169_2560_1_607 C) (Nat.mul (nat_lit 100) ec11169_2560_1_247) (ec11169_2560_1_178 ec11169_2560_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_810 C) ec11169_2560_1_98 ec11169_2560_1_247 (nat_lit 100) (ec11169_2560_1_807 C (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec11169_2560_1_933 C))) (ec11169_2560_1_802 C ec11169_2560_1_25 (ec11169_2560_1_607 C) ec11169_2560_1_358 (ec11169_2560_1_917 C)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_810 C) ec11169_2560_1_571 ec11169_2560_1_572 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_810 C) ec11169_2560_1_539 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2560_1_810 C) ec11169_2560_1_98 (ec11169_2560_1_467 C) ec11169_2560_1_238 ec11169_2560_1_416 (ec11169_2560_1_802 C (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec11169_2560_1_933 C)) (ec11169_2560_1_807 C ec11169_2560_1_81 (ec11169_2560_1_467 C) (ec11169_2560_1_700 C) (ec11169_2560_1_809 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec11169_2560_1_229 (ec11169_2560_1_754 C) (Nat.add ec11169_2560_1_505 ec11169_2560_1_789) ec11169_2560_1_98 (ec11169_2560_1_467 C) (ec11169_2560_1_269 (nat_lit 1)) (ec11169_2560_1_261 ec11169_2560_1_71) (ec11169_2560_1_782 C (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec11169_2560_1_937 C)) (ec11169_2560_1_784 C ec11169_2560_1_71 (ec11169_2560_1_467 C) ec11169_2560_1_553 (ec11169_2560_1_913 C)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec11169_2560_1_788 C ec11169_2560_1_505 ec11169_2560_1_789 Bool.false Bool.false (ec11169_2560_1_787 C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_51 C) (nat_lit 0) ec11169_2560_1_483 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2560_1_781 C)) (ec11169_2560_1_782 C ec11169_2560_1_149 (ec11169_2560_1_51 C) (ec11169_2560_1_702 C) (ec11169_2560_1_780 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules C).1) (ec11169_2560_1_788 C ec11169_2560_1_568 ec11169_2560_1_698 Bool.false Bool.false (ec11169_2560_1_787 C ec11169_2560_1_98 ec11169_2560_1_193 ec11169_2560_1_299 ec11169_2560_1_406 (ec11169_2560_1_784 C (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec11169_2560_1_937 C)) (ec11169_2560_1_782 C ec11169_2560_1_32 ec11169_2560_1_193 ec11169_2560_1_333 (ec11169_2560_1_930 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec11169_2560_1_193 ec11169_2560_1_98 ec11169_2560_1_555)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2560_1_781 C) (ec11169_2560_1_396 C) (ec11169_2560_1_467 C) ec11169_2560_1_602 ec11169_2560_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_2560_1_781 C) (ec11169_2560_1_51 C) ec11169_2560_1_193 ec11169_2560_1_478 ec11169_2560_1_384 (ec11169_2560_1_784 C ec11169_2560_1_149 (ec11169_2560_1_51 C) (ec11169_2560_1_702 C) (ec11169_2560_1_780 C)) (ec11169_2560_1_784 C ec11169_2560_1_32 ec11169_2560_1_193 ec11169_2560_1_333 (ec11169_2560_1_930 C))) (ec11169_2560_1_782 C ec11169_2560_1_71 (ec11169_2560_1_467 C) ec11169_2560_1_553 (ec11169_2560_1_913 C)) (ec11169_2560_1_117 C))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2560_1_810 C) (ec11169_2560_1_500 C) (ec11169_2560_1_607 C) ec11169_2560_1_461 ec11169_2560_1_301 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_810 C) (ec11169_2560_1_467 C) ec11169_2560_1_374 (nat_lit 100) (ec11169_2560_1_802 C ec11169_2560_1_81 (ec11169_2560_1_467 C) (ec11169_2560_1_700 C) (ec11169_2560_1_809 C))) (ec11169_2560_1_807 C ec11169_2560_1_25 (ec11169_2560_1_607 C) ec11169_2560_1_358 (ec11169_2560_1_917 C)) (ec11169_2560_1_819 C)))))) (ec11169_2560_1_891 c C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec11169_2560_1_607 C)) (ec11169_2560_1_797 c C) ec11169_2560_1_452 ec11169_2560_1_275 (ec11169_2560_1_890 c C (ec11169_2560_1_607 C) ec11169_2560_1_411 (nat_lit 1048576) (ec11169_2560_1_884 c C ec11169_2560_1_73 (ec11169_2560_1_607 C) (ec11169_2560_1_829 c C) (ec11169_2560_1_886 c C))) (ec11169_2560_1_885 c C ec11169_2560_1_37 (ec11169_2560_1_797 c C) ec11169_2560_1_334 (ec11169_2560_1_938 c C)) (ec11169_2560_1_805 c C (ec11169_2560_1_607 C) (ec11169_2560_1_801 c C (ec11169_2560_1_616 C) (ec11169_2560_1_33 c) (ec11169_2560_1_919 c C))).1)

private theorem ec11169_2560_1_957 :
    ∀ (c : Real) (C : Nat), @LE.le Real Real.instLE ec11169_2560_1_180 (ec11169_2560_1_797 c C) :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 423624708) ec11169_2560_1_143 (ec11169_2560_1_878 c C) (Nat.add ec11169_2560_1_588 ec11169_2560_1_573) ec11169_2560_1_180 (ec11169_2560_1_797 c C) (Nat.mul (nat_lit 104857600) ec11169_2560_1_206) (ec11169_2560_1_156 ec11169_2560_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_888 c C) ec11169_2560_1_98 ec11169_2560_1_206 (nat_lit 104857600) (ec11169_2560_1_885 c C (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 423624708)) (ec11169_2560_1_946 c C))) (ec11169_2560_1_884 c C ec11169_2560_1_37 (ec11169_2560_1_797 c C) ec11169_2560_1_334 (ec11169_2560_1_938 c C)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec11169_2560_1_956 c C)

private theorem ec11169_2560_1_958 :
    ∀ (c : Real) (C n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2560_1_797 c C) n x → @LT.lt Real Real.instLT (ec11169_2560_1_797 c C) x :=
  fun (c : Real) (C : Nat) ↦ ec11169_2560_1_804 c C

private theorem ec11169_2560_1_962 :
    ∀ (c : Real) (C : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_797 c C) :=
  fun (c : Real) (C : Nat) ↦ ec11169_2560_1_955 c C

private theorem ec11169_2560_1_963 :
    ∀ (c : Real) (C : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec11169_2560_1_586 C)) (ec11169_2560_1_797 c C) :=
  fun (c : Real) (C : Nat) ↦ ec11169_2560_1_940 c C

private theorem ec11169_2560_1_964 :
    ∀ (c : Real) (C n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2560_1_797 c C) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2560_1_797 c C) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (c : Real) (C : Nat) ↦ ec11169_2560_1_806 c C

private theorem ec11169_2560_1_967 :
    ∀ (c : Real) (C : Nat) (c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_797 c C) → @LT.lt Real Real.instLT (ec11169_2560_1_797 c C) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (c : Real) (C : Nat) ↦ ec11169_2560_1_808 c C

private theorem ec11169_2560_1_968 :
    ∀ (i : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec11169_2560_1_98 (Real.log i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec11169_2560_1_98 (Real.log i)) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec11169_2560_1_98 (Real.log i)

private theorem ec11169_2560_1_971 :
    ∀ (R : Real) (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.log R) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.log R) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.log R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.log R) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.log R) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.log R)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.log R) n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.log R) → @LE.le Real Real.instLE (Real.log R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.log R) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (Real.log R)

private theorem ec11169_2560_1_978 :
    ∀ (C : Nat) (R : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.log R) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.log R) (ec11169_2560_1_556 C))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.log R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.log R) (ec11169_2560_1_556 C))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.log R) (ec11169_2560_1_556 C))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec11169_2560_1_556 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.log R)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec11169_2560_1_556 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.log R) (ec11169_2560_1_556 C)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.log R) → @LE.le Real Real.instLE (Real.log R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec11169_2560_1_556 C)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.log R) (ec11169_2560_1_556 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (C : Nat) (R : Real) ↦ ec11169_2560_1_971 R (ec11169_2560_1_556 C)

private theorem ec11169_2560_1_981 :
    ∀ (R x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2560_1_976 R) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2560_1_976 R) y) b → @Eq Real x y → @Eq Real a b :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec11169_2560_1_976 R)

private theorem ec11169_2560_1_982 :
    ∀ (R y a b c : Real), @Eq Real (ec11169_2560_1_976 R) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2560_1_976 R) y) c :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec11169_2560_1_976 R)

private theorem ec11169_2560_1_986 :
    ∀ (R : Real), @Eq Real (ec11169_2560_1_976 R) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2560_1_976 R) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec11169_2560_1_976 R)

private theorem ec11169_2560_1_987 :
    ∀ (C : Nat) (R : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.log R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.log R) (ec11169_2560_1_556 C))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.log R) (ec11169_2560_1_556 C))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec11169_2560_1_556 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.log R)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec11169_2560_1_556 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.log R) (ec11169_2560_1_556 C)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.log R) → @LE.le Real Real.instLE (Real.log R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec11169_2560_1_556 C)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.log R) (ec11169_2560_1_556 C)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (C : Nat) (R : Real) ↦ (ec11169_2560_1_978 C R).2

private theorem ec11169_2560_1_1002 :
    ∀ (C : Nat) (R : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.log R) (ec11169_2560_1_556 C))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec11169_2560_1_556 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.log R))) :=
  fun (C : Nat) (R : Real) ↦ (ec11169_2560_1_987 C R).2.1

private theorem ec11169_2560_1_1007 :
    ∀ (R : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2560_1_988 R) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec11169_2560_1_988 R) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec11169_2560_1_988 R)

private theorem ec11169_2560_1_1011 :
    ∀ (R : Real), @Eq Real (ec11169_2560_1_992 R) (ec11169_2560_1_992 R) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec11169_2560_1_992 R)

private theorem ec11169_2560_1_1013 :
    ∀ (c : Real) (C : Nat) (R : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec11169_2560_1_983 c C R) ec11169_2560_1_518) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2560_1_983 c C R) ec11169_2560_1_518) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec11169_2560_1_983 c C R) ec11169_2560_1_518

private theorem ec11169_2560_1_1019 :
    ∀ (C : Nat) (R : Real), @Eq Real (ec11169_2560_1_1006 C R) (ec11169_2560_1_1006 C R) :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec11169_2560_1_1006 C R)

private theorem ec11169_2560_1_1022 :
    ∀ (C : Nat) (R : Real), @Eq Real (ec11169_2560_1_1003 C R) (ec11169_2560_1_1003 C R) :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec11169_2560_1_1003 C R)

private theorem ec11169_2560_1_1025 :
    ∀ (i : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2560_1_961 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2560_1_961 i) ec11169_2560_1_82)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2560_1_961 i) ec11169_2560_1_82)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec11169_2560_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2560_1_961 i)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec11169_2560_1_961 i) → @LE.le Real Real.instLE (ec11169_2560_1_961 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2560_1_961 i) ec11169_2560_1_82) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (i : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec11169_2560_1_961 i) ec11169_2560_1_82 ((by decide +kernel))).2

private theorem ec11169_2560_1_1032 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439576066097160) ec11169_2560_1_84 (ec11169_2560_1_991 i) ec11169_2560_1_84 (ec11169_2560_1_991 i) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1801439576066097160) ec11169_2560_1_84 (ec11169_2560_1_991 i)

private theorem ec11169_2560_1_1036 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439576066097160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439576066097160) ec11169_2560_1_84 (ec11169_2560_1_991 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576066097160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439576066097160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439576066097160) ec11169_2560_1_84 (ec11169_2560_1_991 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_84 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1801439576066097160) ec11169_2560_1_84 (ec11169_2560_1_991 i)

private theorem ec11169_2560_1_1037 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129284) ec11169_2560_1_54 (ec11169_2560_1_1000 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129284) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475739525896764129284) ec11169_2560_1_54 (ec11169_2560_1_1000 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_54 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1475739525896764129284) ec11169_2560_1_54 (ec11169_2560_1_1000 R)

private theorem ec11169_2560_1_1038 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129284) ec11169_2560_1_54 (ec11169_2560_1_1000 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129284) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475739525896764129284) ec11169_2560_1_54 (ec11169_2560_1_1000 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_54 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1475739525896764129284) ec11169_2560_1_54 (ec11169_2560_1_1000 R)

private theorem ec11169_2560_1_1039 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439576066097160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439576066097160) ec11169_2560_1_84 (ec11169_2560_1_991 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576066097160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439576066097160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439576066097160) ec11169_2560_1_84 (ec11169_2560_1_991 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_84 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1801439576066097160) ec11169_2560_1_84 (ec11169_2560_1_991 i)

private theorem ec11169_2560_1_1040 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129284) ec11169_2560_1_54 (ec11169_2560_1_1000 R) ec11169_2560_1_54 (ec11169_2560_1_1000 R) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1475739525896764129284) ec11169_2560_1_54 (ec11169_2560_1_1000 R)

private theorem ec11169_2560_1_1041 :
    ∀ (i : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec11169_2560_1_961 i) ec11169_2560_1_82)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec11169_2560_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2560_1_961 i))) :=
  fun (i : Real) ↦ (ec11169_2560_1_1025 i).2.1

private theorem ec11169_2560_1_1046 :
    ∀ (i x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1035 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1035 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1035 i) (Nat.add k l) Bool.true :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1035 i)

private theorem ec11169_2560_1_1047 :
    ∀ (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1034 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1034 R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1034 R) (Nat.add k l) Bool.true :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1034 R)

private theorem ec11169_2560_1_1048 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec11169_2560_1_118 (ec11169_2560_1_1016 R) ec11169_2560_1_118 (ec11169_2560_1_1016 R) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 264) ec11169_2560_1_118 (ec11169_2560_1_1016 R)

private theorem ec11169_2560_1_1051 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240) ec11169_2560_1_137 (ec11169_2560_1_1023 i) ec11169_2560_1_137 (ec11169_2560_1_1023 i) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 240) ec11169_2560_1_137 (ec11169_2560_1_1023 i)

private theorem ec11169_2560_1_1052 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec11169_2560_1_118 (ec11169_2560_1_1016 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec11169_2560_1_118 (ec11169_2560_1_1016 R) d t :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 264) ec11169_2560_1_118 (ec11169_2560_1_1016 R)

private theorem ec11169_2560_1_1054 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240) ec11169_2560_1_137 (ec11169_2560_1_1023 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 240) ec11169_2560_1_137 (ec11169_2560_1_1023 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_137 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 240) ec11169_2560_1_137 (ec11169_2560_1_1023 i)

private theorem ec11169_2560_1_1055 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240) ec11169_2560_1_137 (ec11169_2560_1_1023 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240) ec11169_2560_1_137 (ec11169_2560_1_1023 i) d t :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 240) ec11169_2560_1_137 (ec11169_2560_1_1023 i)

private theorem ec11169_2560_1_1057 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44064) ec11169_2560_1_217 (ec11169_2560_1_1021 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44064) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44064) ec11169_2560_1_217 (ec11169_2560_1_1021 R) d t :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44064) ec11169_2560_1_217 (ec11169_2560_1_1021 R)

private theorem ec11169_2560_1_1059 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44064) ec11169_2560_1_217 (ec11169_2560_1_1021 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44064) ec11169_2560_1_217 (ec11169_2560_1_1021 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_217 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44064) ec11169_2560_1_217 (ec11169_2560_1_1021 R)

private theorem ec11169_2560_1_1060 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec11169_2560_1_118 (ec11169_2560_1_1016 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264) ec11169_2560_1_118 (ec11169_2560_1_1016 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_118 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 264) ec11169_2560_1_118 (ec11169_2560_1_1016 R)

private theorem ec11169_2560_1_1061 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44064) ec11169_2560_1_217 (ec11169_2560_1_1021 R) ec11169_2560_1_217 (ec11169_2560_1_1021 R) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44064) ec11169_2560_1_217 (ec11169_2560_1_1021 R)

private theorem ec11169_2560_1_1062 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44064) ec11169_2560_1_217 (ec11169_2560_1_1021 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44064) ec11169_2560_1_217 (ec11169_2560_1_1021 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_217 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44064) ec11169_2560_1_217 (ec11169_2560_1_1021 R)

private theorem ec11169_2560_1_1063 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec11169_2560_1_118 (ec11169_2560_1_1016 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264) ec11169_2560_1_118 (ec11169_2560_1_1016 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_118 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 264) ec11169_2560_1_118 (ec11169_2560_1_1016 R)

private theorem ec11169_2560_1_1064 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240) ec11169_2560_1_137 (ec11169_2560_1_1023 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 240) ec11169_2560_1_137 (ec11169_2560_1_1023 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_137 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 240) ec11169_2560_1_137 (ec11169_2560_1_1023 i)

private theorem ec11169_2560_1_1068 :
    ∀ (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1050 R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1050 R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1050 R) (Nat.add k l) (Bool.or s t) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1050 R)

private theorem ec11169_2560_1_1069 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115343360520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115343360520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115343360520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_133 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R)

private theorem ec11169_2560_1_1070 :
    ∀ (R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1066 R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1066 R) (Nat.mul (Nat.succ n) k) s :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1066 R)

private theorem ec11169_2560_1_1071 :
    ∀ (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1066 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1066 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1066 R)

private theorem ec11169_2560_1_1072 :
    ∀ (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1066 R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1066 R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1066 R) (Nat.add k l) (Bool.or s t) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1066 R)

private theorem ec11169_2560_1_1074 :
    ∀ (i : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1065 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1065 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1065 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1065 i)

private theorem ec11169_2560_1_1075 :
    ∀ (i : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1065 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2560_1_1065 i)

private theorem ec11169_2560_1_1076 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11534336012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336012) ec11169_2560_1_70 (ec11169_2560_1_1031 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11534336012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11534336012) ec11169_2560_1_70 (ec11169_2560_1_1031 c C R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_70 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11534336012) ec11169_2560_1_70 (ec11169_2560_1_1031 c C R)

private theorem ec11169_2560_1_1078 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11534336012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336012) ec11169_2560_1_70 (ec11169_2560_1_1031 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11534336012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11534336012) ec11169_2560_1_70 (ec11169_2560_1_1031 c C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_70 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11534336012) ec11169_2560_1_70 (ec11169_2560_1_1031 c C R)

private theorem ec11169_2560_1_1079 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336012) ec11169_2560_1_70 (ec11169_2560_1_1031 c C R) ec11169_2560_1_70 (ec11169_2560_1_1031 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 11534336012) ec11169_2560_1_70 (ec11169_2560_1_1031 c C R)

private theorem ec11169_2560_1_1081 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R)

private theorem ec11169_2560_1_1083 :
    ∀ (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1066 R) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1066 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_1066 R)

private theorem ec11169_2560_1_1087 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1050 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2560_1_1050 R)

private theorem ec11169_2560_1_1088 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115343360520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115343360520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115343360520) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R) d t :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R)

private theorem ec11169_2560_1_1089 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115343360520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115343360520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115343360520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_133 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R)

private theorem ec11169_2560_1_1090 :
    ∀ (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1066 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1066 R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1066 R) (Nat.add k l) Bool.true :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1066 R)

private theorem ec11169_2560_1_1091 :
    ∀ (c : Real) (C : Nat) (R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1085 c C R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1085 c C R) (Nat.mul (Nat.succ n) k) s :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1085 c C R)

private theorem ec11169_2560_1_1092 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194306640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194306640) ec11169_2560_1_214 (ec11169_2560_1_1045 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194306640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194306640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194306640) ec11169_2560_1_214 (ec11169_2560_1_1045 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_214 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194306640) ec11169_2560_1_214 (ec11169_2560_1_1045 i)

private theorem ec11169_2560_1_1093 :
    ∀ (R y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1050 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1050 R) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1050 R) (Nat.add k l) Bool.false :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2560_1_1050 R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec11169_2560_1_1094 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194306640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194306640) ec11169_2560_1_214 (ec11169_2560_1_1045 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194306640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194306640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194306640) ec11169_2560_1_214 (ec11169_2560_1_1045 i) d t :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194306640) ec11169_2560_1_214 (ec11169_2560_1_1045 i)

private theorem ec11169_2560_1_1095 :
    ∀ (c : Real) (C : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1073 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1073 c C R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1073 c C R) (Nat.add k l) Bool.true :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1073 c C R)

private theorem ec11169_2560_1_1096 :
    ∀ (c : Real) (C : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1085 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1085 c C R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1085 c C R) (Nat.add k l) Bool.true :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1085 c C R)

private theorem ec11169_2560_1_1097 :
    ∀ (c : Real) (C : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1085 c C R) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1085 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_1085 c C R)

private theorem ec11169_2560_1_1098 :
    ∀ (i y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1065 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1065 i) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1065 i) (Nat.add k l) Bool.false :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2560_1_1065 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec11169_2560_1_1099 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194306640) ec11169_2560_1_214 (ec11169_2560_1_1045 i) ec11169_2560_1_214 (ec11169_2560_1_1045 i) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194306640) ec11169_2560_1_214 (ec11169_2560_1_1045 i)

private theorem ec11169_2560_1_1100 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194306640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194306640) ec11169_2560_1_214 (ec11169_2560_1_1045 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194306640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194306640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194306640) ec11169_2560_1_214 (ec11169_2560_1_1045 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_214 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194306640) ec11169_2560_1_214 (ec11169_2560_1_1045 i)

private theorem ec11169_2560_1_1101 :
    ∀ (c : Real) (C : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1085 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1085 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1085 c C R)

private theorem ec11169_2560_1_1103 :
    ∀ (c : Real) (C : Nat) (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1085 c C R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1085 c C R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1085 c C R) (Nat.add k l) (Bool.or s t) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1085 c C R)

private theorem ec11169_2560_1_1105 :
    ∀ (i x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1102 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1102 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1102 i) (Nat.add k l) Bool.true :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1102 i)

private theorem ec11169_2560_1_1106 :
    ∀ (i x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1102 i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1102 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_1102 i)

private theorem ec11169_2560_1_1107 :
    ∀ (i : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1102 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1102 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1102 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1102 i)

private theorem ec11169_2560_1_1108 :
    ∀ (i : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1102 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1102 i) (Nat.mul (Nat.succ n) k) s :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1102 i)

private theorem ec11169_2560_1_1109 :
    ∀ (i x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1102 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1102 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1102 i)

private theorem ec11169_2560_1_1111 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439576066097164) ec11169_2560_1_116 (ec11169_2560_1_1084 i) ec11169_2560_1_116 (ec11169_2560_1_1084 i) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1801439576066097164) ec11169_2560_1_116 (ec11169_2560_1_1084 i)

private theorem ec11169_2560_1_1113 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i) ec11169_2560_1_128 (ec11169_2560_1_1080 i) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i)

private theorem ec11169_2560_1_1114 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_128 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i)

private theorem ec11169_2560_1_1115 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439576066097164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439576066097164) ec11169_2560_1_116 (ec11169_2560_1_1084 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576066097164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439576066097164) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439576066097164) ec11169_2560_1_116 (ec11169_2560_1_1084 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_116 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1801439576066097164) ec11169_2560_1_116 (ec11169_2560_1_1084 i)

private theorem ec11169_2560_1_1117 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_128 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i)

private theorem ec11169_2560_1_1118 :
    ∀ (i : Real) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i)) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec11169_2560_1_128 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i)) k Bool.true → @LT.lt Real Real.instLT x y :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i)

private theorem ec11169_2560_1_1119 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439576066097164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439576066097164) ec11169_2560_1_116 (ec11169_2560_1_1084 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576066097164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439576066097164) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439576066097164) ec11169_2560_1_116 (ec11169_2560_1_1084 i) d t :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1801439576066097164) ec11169_2560_1_116 (ec11169_2560_1_1084 i)

private theorem ec11169_2560_1_1120 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i) d t :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i)

private theorem ec11169_2560_1_1121 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439576066097164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439576066097164) ec11169_2560_1_116 (ec11169_2560_1_1084 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576066097164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439576066097164) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439576066097164) ec11169_2560_1_116 (ec11169_2560_1_1084 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_116 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1801439576066097164) ec11169_2560_1_116 (ec11169_2560_1_1084 i)

private theorem ec11169_2560_1_1123 :
    ∀ (i x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1112 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1112 i) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1112 i) (Nat.add k l) Bool.false :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2560_1_1112 i)

private theorem ec11169_2560_1_1124 :
    ∀ (i : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1112 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1112 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1112 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1112 i)

private theorem ec11169_2560_1_1126 :
    ∀ (i : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1112 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_2560_1_1112 i)

private theorem ec11169_2560_1_1129 :
    ∀ (i : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1112 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2560_1_1112 i)

private theorem ec11169_2560_1_1130 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439576070553604) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439576070553604) ec11169_2560_1_114 (ec11169_2560_1_1110 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576070553604) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439576070553604) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439576070553604) ec11169_2560_1_114 (ec11169_2560_1_1110 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_114 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1801439576070553604) ec11169_2560_1_114 (ec11169_2560_1_1110 i)

private theorem ec11169_2560_1_1131 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439576070553604) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439576070553604) ec11169_2560_1_114 (ec11169_2560_1_1110 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576070553604) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439576070553604) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439576070553604) ec11169_2560_1_114 (ec11169_2560_1_1110 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_114 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1801439576070553604) ec11169_2560_1_114 (ec11169_2560_1_1110 i)

private theorem ec11169_2560_1_1133 :
    ∀ (i : Real) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1112 i) ec11169_2560_1_342 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1112 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1112 i) (Nat.add ec11169_2560_1_342 l) (Bool.or s t) :=
  fun (i : Real) ↦ ec11169_2560_1_1124 i ec11169_2560_1_342

private theorem ec11169_2560_1_1134 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439576070553604) ec11169_2560_1_114 (ec11169_2560_1_1110 i) ec11169_2560_1_114 (ec11169_2560_1_1110 i) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1801439576070553604) ec11169_2560_1_114 (ec11169_2560_1_1110 i)

private theorem ec11169_2560_1_1135 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439576070553604) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439576070553604) ec11169_2560_1_114 (ec11169_2560_1_1110 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576070553604) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439576070553604) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439576070553604) ec11169_2560_1_114 (ec11169_2560_1_1110 i) d t :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1801439576070553604) ec11169_2560_1_114 (ec11169_2560_1_1110 i)

private theorem ec11169_2560_1_1136 :
    ∀ (i x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1132 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1132 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1132 i)

private theorem ec11169_2560_1_1138 :
    ∀ (i x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1132 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1132 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1132 i) (Nat.add k l) Bool.true :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1132 i)

private theorem ec11169_2560_1_1143 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R)

private theorem ec11169_2560_1_1144 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R) d t :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R)

private theorem ec11169_2560_1_1146 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_149 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R)

private theorem ec11169_2560_1_1148 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_149 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R)

private theorem ec11169_2560_1_1152 :
    ∀ (i : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1132 i) ec11169_2560_1_98 ec11169_2560_1_253 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1132 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2560_1_98) (Nat.mul n ec11169_2560_1_253) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_1132 i) ec11169_2560_1_98 ec11169_2560_1_253

private theorem ec11169_2560_1_1153 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27487790956548) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27487790956548) ec11169_2560_1_138 (ec11169_2560_1_1142 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27487790956548) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27487790956548) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27487790956548) ec11169_2560_1_138 (ec11169_2560_1_1142 i) d t :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 27487790956548) ec11169_2560_1_138 (ec11169_2560_1_1142 i)

private theorem ec11169_2560_1_1154 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4616) ec11169_2560_1_144 (ec11169_2560_1_1140 R) ec11169_2560_1_144 (ec11169_2560_1_1140 R) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4616) ec11169_2560_1_144 (ec11169_2560_1_1140 R)

private theorem ec11169_2560_1_1157 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129364) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec11169_2560_1_142 (ec11169_2560_1_1137 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129364) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec11169_2560_1_142 (ec11169_2560_1_1137 i) d t :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1475739525896764129364) ec11169_2560_1_142 (ec11169_2560_1_1137 i)

private theorem ec11169_2560_1_1158 :
    ∀ (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1157890052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1157890052) ec11169_2560_1_110 (ec11169_2560_1_1141 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157890052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1157890052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1157890052) ec11169_2560_1_110 (ec11169_2560_1_1141 C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_110 d) :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1157890052) ec11169_2560_1_110 (ec11169_2560_1_1141 C R)

private theorem ec11169_2560_1_1159 :
    ∀ (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1157890052) ec11169_2560_1_110 (ec11169_2560_1_1141 C R) ec11169_2560_1_110 (ec11169_2560_1_1141 C R) :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1157890052) ec11169_2560_1_110 (ec11169_2560_1_1141 C R)

private theorem ec11169_2560_1_1161 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129364) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec11169_2560_1_142 (ec11169_2560_1_1137 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129364) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475739525896764129364) ec11169_2560_1_142 (ec11169_2560_1_1137 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_142 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1475739525896764129364) ec11169_2560_1_142 (ec11169_2560_1_1137 i)

private theorem ec11169_2560_1_1163 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4616) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4616) ec11169_2560_1_144 (ec11169_2560_1_1140 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4616) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4616) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4616) ec11169_2560_1_144 (ec11169_2560_1_1140 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_144 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4616) ec11169_2560_1_144 (ec11169_2560_1_1140 R)

private theorem ec11169_2560_1_1164 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4616) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4616) ec11169_2560_1_144 (ec11169_2560_1_1140 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4616) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4616) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4616) ec11169_2560_1_144 (ec11169_2560_1_1140 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_144 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4616) ec11169_2560_1_144 (ec11169_2560_1_1140 R)

private theorem ec11169_2560_1_1165 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27487790956548) ec11169_2560_1_138 (ec11169_2560_1_1142 i) ec11169_2560_1_138 (ec11169_2560_1_1142 i) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 27487790956548) ec11169_2560_1_138 (ec11169_2560_1_1142 i)

private theorem ec11169_2560_1_1167 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4616) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4616) ec11169_2560_1_144 (ec11169_2560_1_1140 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4616) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4616) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4616) ec11169_2560_1_144 (ec11169_2560_1_1140 R) d t :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4616) ec11169_2560_1_144 (ec11169_2560_1_1140 R)

private theorem ec11169_2560_1_1168 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec11169_2560_1_142 (ec11169_2560_1_1137 i) ec11169_2560_1_142 (ec11169_2560_1_1137 i) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1475739525896764129364) ec11169_2560_1_142 (ec11169_2560_1_1137 i)

private theorem ec11169_2560_1_1169 :
    ∀ (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1157890052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1157890052) ec11169_2560_1_110 (ec11169_2560_1_1141 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157890052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1157890052) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1157890052) ec11169_2560_1_110 (ec11169_2560_1_1141 C R) d t :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1157890052) ec11169_2560_1_110 (ec11169_2560_1_1141 C R)

private theorem ec11169_2560_1_1170 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27487790956548) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27487790956548) ec11169_2560_1_138 (ec11169_2560_1_1142 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27487790956548) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27487790956548) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27487790956548) ec11169_2560_1_138 (ec11169_2560_1_1142 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_138 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 27487790956548) ec11169_2560_1_138 (ec11169_2560_1_1142 i)

private theorem ec11169_2560_1_1171 :
    ∀ (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1157890052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1157890052) ec11169_2560_1_110 (ec11169_2560_1_1141 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157890052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1157890052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1157890052) ec11169_2560_1_110 (ec11169_2560_1_1141 C R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_110 d) :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1157890052) ec11169_2560_1_110 (ec11169_2560_1_1141 C R)

private theorem ec11169_2560_1_1172 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129364) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec11169_2560_1_142 (ec11169_2560_1_1137 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129364) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475739525896764129364) ec11169_2560_1_142 (ec11169_2560_1_1137 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_142 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1475739525896764129364) ec11169_2560_1_142 (ec11169_2560_1_1137 i)

private theorem ec11169_2560_1_1173 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27487790956548) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27487790956548) ec11169_2560_1_138 (ec11169_2560_1_1142 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27487790956548) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27487790956548) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27487790956548) ec11169_2560_1_138 (ec11169_2560_1_1142 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_138 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 27487790956548) ec11169_2560_1_138 (ec11169_2560_1_1142 i)

private theorem ec11169_2560_1_1174 :
    ∀ (C : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1160 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1160 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1160 C R)

private theorem ec11169_2560_1_1175 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec11169_2560_1_61 (ec11169_2560_1_1145 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec11169_2560_1_61 (ec11169_2560_1_1145 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_61 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 84) ec11169_2560_1_61 (ec11169_2560_1_1145 i)

private theorem ec11169_2560_1_1177 :
    ∀ (i x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1162 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1162 i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1162 i) (Nat.add k l) Bool.true :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1162 i)

private theorem ec11169_2560_1_1178 :
    ∀ (i x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1155 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1155 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1155 i)

private theorem ec11169_2560_1_1179 :
    ∀ (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1156 R) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1156 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_1156 R)

private theorem ec11169_2560_1_1180 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec11169_2560_1_61 (ec11169_2560_1_1145 i) ec11169_2560_1_61 (ec11169_2560_1_1145 i) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 84) ec11169_2560_1_61 (ec11169_2560_1_1145 i)

private theorem ec11169_2560_1_1182 :
    ∀ (i : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec11169_2560_1_61 (ec11169_2560_1_1145 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec11169_2560_1_61 (ec11169_2560_1_1145 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_61 d) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 84) ec11169_2560_1_61 (ec11169_2560_1_1145 i)

private theorem ec11169_2560_1_1183 :
    ∀ (i x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1162 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1162 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1162 i)

private theorem ec11169_2560_1_1185 :
    ∀ (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1156 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1156 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1156 R)

private theorem ec11169_2560_1_1186 :
    ∀ (C : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1160 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1160 C R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1160 C R) (Nat.add k l) Bool.true :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1160 C R)

private theorem ec11169_2560_1_1187 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11534336120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11534336120) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_222 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R)

private theorem ec11169_2560_1_1188 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11534336120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11534336120) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_222 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R)

private theorem ec11169_2560_1_1189 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2560_1_797 c C) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false i) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) ↦ ec11169_2560_1_964 c C (nat_lit 2) i (@id (ec11169_2560_1_811 c C i) (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Real ec11169_2560_1_3 (ec11169_2560_1_814 c C) (ec11169_2560_1_827 c C) i genericMarker.1.2.1.1.1.1))

private theorem ec11169_2560_1_1190 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R)

private theorem ec11169_2560_1_1191 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11534336120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11534336120) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R) d t :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R)

private theorem ec11169_2560_1_1193 :
    ∀ (C : Nat) (R : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1160 C R) ec11169_2560_1_98 ec11169_2560_1_251 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1160 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2560_1_98) (Nat.mul n ec11169_2560_1_251) :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_1160 C R) ec11169_2560_1_98 ec11169_2560_1_251

private theorem ec11169_2560_1_1194 :
    ∀ (c : Real) (C : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1192 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1192 c C R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1192 c C R) (Nat.add k l) Bool.true :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1192 c C R)

private theorem ec11169_2560_1_1195 :
    ∀ (c : Real) (C : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1192 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1192 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1192 c C R)

private theorem ec11169_2560_1_1196 :
    ∀ (i : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1162 i) ec11169_2560_1_98 ec11169_2560_1_202 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1162 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2560_1_98) (Nat.mul n ec11169_2560_1_202) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_1162 i) ec11169_2560_1_98 ec11169_2560_1_202

private theorem ec11169_2560_1_1198 :
    ∀ (c : Real) (C : Nat) (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1192 c C R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1192 c C R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1192 c C R) (Nat.add k l) (Bool.or s t) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1192 c C R)

private theorem ec11169_2560_1_1199 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129284) ec11169_2560_1_54 (ec11169_2560_1_1000 R) ec11169_2560_1_47 ec11169_2560_1_356 :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1475739525896764129284) ec11169_2560_1_54 (ec11169_2560_1_1000 R) ec11169_2560_1_47 (ec11169_2560_1_959 R) ec11169_2560_1_356 (ec11169_2560_1_1040 R)

private theorem ec11169_2560_1_1200 :
    ∀ (c : Real) (C : Nat) (R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1192 c C R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1192 c C R) (Nat.mul (Nat.succ n) k) s :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1192 c C R)

private theorem ec11169_2560_1_1201 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439576066097160) ec11169_2560_1_84 (ec11169_2560_1_991 i) ec11169_2560_1_30 ec11169_2560_1_347 :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1801439576066097160) ec11169_2560_1_84 (ec11169_2560_1_991 i) ec11169_2560_1_30 (ec11169_2560_1_961 i) ec11169_2560_1_347 (ec11169_2560_1_1032 i)

private theorem ec11169_2560_1_1203 :
    ∀ (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 451700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 451700) ec11169_2560_1_131 (ec11169_2560_1_1176 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 451700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 451700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 451700) ec11169_2560_1_131 (ec11169_2560_1_1176 C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_131 d) :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 451700) ec11169_2560_1_131 (ec11169_2560_1_1176 C R)

private theorem ec11169_2560_1_1204 :
    ∀ (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 451700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 451700) ec11169_2560_1_131 (ec11169_2560_1_1176 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 451700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 451700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 451700) ec11169_2560_1_131 (ec11169_2560_1_1176 C R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_131 d) :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 451700) ec11169_2560_1_131 (ec11169_2560_1_1176 C R)

private theorem ec11169_2560_1_1205 :
    ∀ (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 451700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 451700) ec11169_2560_1_131 (ec11169_2560_1_1176 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 451700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 451700) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 451700) ec11169_2560_1_131 (ec11169_2560_1_1176 C R) d t :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 451700) ec11169_2560_1_131 (ec11169_2560_1_1176 C R)

private theorem ec11169_2560_1_1206 :
    ∀ (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 451700) ec11169_2560_1_131 (ec11169_2560_1_1176 C R) ec11169_2560_1_131 (ec11169_2560_1_1176 C R) :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 451700) ec11169_2560_1_131 (ec11169_2560_1_1176 C R)

private theorem ec11169_2560_1_1208 :
    ∀ (C : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1202 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1202 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1202 C R)

private theorem ec11169_2560_1_1210 :
    ∀ (C : Nat) (R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1202 C R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1202 C R) (Nat.mul (Nat.succ n) k) s :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1202 C R)

private theorem ec11169_2560_1_1211 :
    ∀ (c : Real) (C : Nat) (R : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1192 c C R) ec11169_2560_1_98 ec11169_2560_1_312 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1192 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2560_1_98) (Nat.mul n ec11169_2560_1_312) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_1192 c C R) ec11169_2560_1_98 ec11169_2560_1_312

private theorem ec11169_2560_1_1212 :
    ∀ (C : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1202 C R) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1202 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_1202 C R)

private theorem ec11169_2560_1_1214 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1792520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1792520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1792520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_252 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R)

private theorem ec11169_2560_1_1215 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1792520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1792520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1792520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_252 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R)

private theorem ec11169_2560_1_1216 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1792520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1792520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1792520) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R) d t :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R)

private theorem ec11169_2560_1_1217 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R)

private theorem ec11169_2560_1_1218 :
    ∀ (c : Real) (C : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1213 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1213 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1213 c C R)

private theorem ec11169_2560_1_1219 :
    ∀ (c : Real) (C : Nat) (R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1213 c C R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1213 c C R) (Nat.mul (Nat.succ n) k) s :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1213 c C R)

private theorem ec11169_2560_1_1220 :
    ∀ (c : Real) (C : Nat) (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1213 c C R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1213 c C R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1213 c C R) (Nat.add k l) (Bool.or s t) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1213 c C R)

private theorem ec11169_2560_1_1221 :
    ∀ (c : Real) (C : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1213 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1213 c C R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1213 c C R) (Nat.add k l) Bool.true :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1213 c C R)

private theorem ec11169_2560_1_1222 :
    ∀ (c : Real) (C : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1213 c C R) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1213 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_1213 c C R)

private theorem ec11169_2560_1_1223 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240) ec11169_2560_1_137 (ec11169_2560_1_1023 i) ec11169_2560_1_56 ec11169_2560_1_662 :=
  fun (i : Real) ↦ ec11169_2560_1_1055 i ec11169_2560_1_56 (ec11169_2560_1_972 i) ec11169_2560_1_662 (ec11169_2560_1_1051 i)

private theorem ec11169_2560_1_1224 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec11169_2560_1_118 (ec11169_2560_1_1016 R) ec11169_2560_1_57 ec11169_2560_1_663 :=
  fun (R : Real) ↦ ec11169_2560_1_1052 R ec11169_2560_1_57 (ec11169_2560_1_976 R) ec11169_2560_1_663 (ec11169_2560_1_1048 R)

private theorem ec11169_2560_1_1225 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2560_1_797 c C) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2560_1_960 i)) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) ↦ ec11169_2560_1_964 c C (nat_lit 1) (ec11169_2560_1_960 i) (ec11169_2560_1_1189 c C i genericMarker)

private theorem ec11169_2560_1_1226 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44064) ec11169_2560_1_217 (ec11169_2560_1_1021 R) ec11169_2560_1_113 ec11169_2560_1_730 :=
  fun (R : Real) ↦ ec11169_2560_1_1057 R ec11169_2560_1_113 (ec11169_2560_1_976 R) ec11169_2560_1_730 (ec11169_2560_1_1061 R)

private theorem ec11169_2560_1_1229 :
    ∀ (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4716) ec11169_2560_1_249 (ec11169_2560_1_1227 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4716) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4716) ec11169_2560_1_249 (ec11169_2560_1_1227 C R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_249 d) :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4716) ec11169_2560_1_249 (ec11169_2560_1_1227 C R)

private theorem ec11169_2560_1_1230 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R) ec11169_2560_1_87 ec11169_2560_1_642 :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1088 c C R ec11169_2560_1_87 (ec11169_2560_1_983 c C R) ec11169_2560_1_642 (ec11169_2560_1_1081 c C R)

private theorem ec11169_2560_1_1231 :
    ∀ (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4716) ec11169_2560_1_249 (ec11169_2560_1_1227 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4716) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4716) ec11169_2560_1_249 (ec11169_2560_1_1227 C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_249 d) :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4716) ec11169_2560_1_249 (ec11169_2560_1_1227 C R)

private theorem ec11169_2560_1_1233 :
    ∀ (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4716) ec11169_2560_1_249 (ec11169_2560_1_1227 C R) ec11169_2560_1_249 (ec11169_2560_1_1227 C R) :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4716) ec11169_2560_1_249 (ec11169_2560_1_1227 C R)

private theorem ec11169_2560_1_1235 :
    ∀ (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4716) ec11169_2560_1_249 (ec11169_2560_1_1227 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4716) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4716) ec11169_2560_1_249 (ec11169_2560_1_1227 C R) d t :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4716) ec11169_2560_1_249 (ec11169_2560_1_1227 C R)

private theorem ec11169_2560_1_1236 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336012) ec11169_2560_1_70 (ec11169_2560_1_1031 c C R) ec11169_2560_1_50 ec11169_2560_1_353 :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 11534336012) ec11169_2560_1_70 (ec11169_2560_1_1031 c C R) ec11169_2560_1_50 (ec11169_2560_1_983 c C R) ec11169_2560_1_353 (ec11169_2560_1_1079 c C R)

private theorem ec11169_2560_1_1237 :
    ∀ (C : Nat) (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1232 C R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1232 C R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1232 C R) (Nat.add k l) (Bool.or s t) :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1232 C R)

private theorem ec11169_2560_1_1238 :
    ∀ (C : Nat) (R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1232 C R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1232 C R) (Nat.mul (Nat.succ n) k) s :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1232 C R)

private theorem ec11169_2560_1_1239 :
    ∀ (C : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1232 C R) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1232 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_1232 C R)

private theorem ec11169_2560_1_1240 :
    ∀ (C : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1232 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1232 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1232 C R)

private theorem ec11169_2560_1_1244 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_241 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R)

private theorem ec11169_2560_1_1245 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_241 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R)

private theorem ec11169_2560_1_1246 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194306640) ec11169_2560_1_214 (ec11169_2560_1_1045 i) ec11169_2560_1_121 ec11169_2560_1_732 :=
  fun (i : Real) ↦ ec11169_2560_1_1094 i ec11169_2560_1_121 (ec11169_2560_1_998 i) ec11169_2560_1_732 (ec11169_2560_1_1099 i)

private theorem ec11169_2560_1_1247 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176760) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R) d t :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R)

private theorem ec11169_2560_1_1248 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R)

private theorem ec11169_2560_1_1249 :
    ∀ (c : Real) (C : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1242 c C R) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1242 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_1242 c C R)

private theorem ec11169_2560_1_1250 :
    ∀ (c : Real) (C : Nat) (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1242 c C R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1242 c C R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1242 c C R) (Nat.add k l) (Bool.or s t) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1242 c C R)

private theorem ec11169_2560_1_1251 :
    ∀ (c : Real) (C : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1242 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1242 c C R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1242 c C R) (Nat.add k l) Bool.true :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1242 c C R)

private theorem ec11169_2560_1_1252 :
    ∀ (c : Real) (C : Nat) (R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1242 c C R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1242 c C R) (Nat.mul (Nat.succ n) k) s :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1242 c C R)

private theorem ec11169_2560_1_1253 :
    ∀ (c : Real) (C : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1242 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1242 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1242 c C R)

private theorem ec11169_2560_1_1254 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475739525896764129284) ec11169_2560_1_54 (ec11169_2560_1_1000 R)) ec11169_2560_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_54 (nat_lit 1)) :=
  fun (R : Real) ↦ ec11169_2560_1_1038 R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129284)) (ec11169_2560_1_1199 R)

private theorem ec11169_2560_1_1255 :
    ∀ (i : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439576066097160) ec11169_2560_1_84 (ec11169_2560_1_991 i)) ec11169_2560_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_84 (nat_lit 1)) :=
  fun (i : Real) ↦ ec11169_2560_1_1039 i (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1801439576066097160)) (ec11169_2560_1_1201 i)

private theorem ec11169_2560_1_1256 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → @LT.lt Real Real.instLT (ec11169_2560_1_797 c C) (ec11169_2560_1_977 i) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) ↦ ec11169_2560_1_958 c C (nat_lit 1) (ec11169_2560_1_977 i) (ec11169_2560_1_1225 c C i genericMarker)

private theorem ec11169_2560_1_1257 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_960 i) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) ↦ ec11169_2560_1_967 c C (ec11169_2560_1_960 i) (ec11169_2560_1_962 c C) (ec11169_2560_1_958 c C (nat_lit 2) (ec11169_2560_1_960 i) (ec11169_2560_1_1189 c C i genericMarker))

private theorem ec11169_2560_1_1258 :
    ∀ (c : Real) (C : Nat) (R : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1242 c C R) ec11169_2560_1_98 ec11169_2560_1_399 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1242 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2560_1_98) (Nat.mul n ec11169_2560_1_399) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1249 c C R ec11169_2560_1_98 ec11169_2560_1_399

private theorem ec11169_2560_1_1261 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i) ec11169_2560_1_90 (ec11169_2560_1_996 i) :=
  fun (i : Real) ↦ ec11169_2560_1_1120 i ec11169_2560_1_90 (ec11169_2560_1_961 i) (ec11169_2560_1_996 i) (ec11169_2560_1_1113 i)

private theorem ec11169_2560_1_1262 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439576066097164) ec11169_2560_1_116 (ec11169_2560_1_1084 i) ec11169_2560_1_86 (ec11169_2560_1_994 i) :=
  fun (i : Real) ↦ ec11169_2560_1_1119 i ec11169_2560_1_86 (ec11169_2560_1_961 i) (ec11169_2560_1_994 i) (ec11169_2560_1_1111 i)

private theorem ec11169_2560_1_1263 :
    ∀ (i : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec11169_2560_1_961 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_128 ec11169_2560_1_90) :=
  fun (i : Real) ↦ ec11169_2560_1_1114 i ec11169_2560_1_90 (ec11169_2560_1_961 i) (ec11169_2560_1_996 i) (ec11169_2560_1_1113 i)

private theorem ec11169_2560_1_1264 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_960 i) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_960 i) (ec11169_2560_1_1257 c C i genericMarker)

private theorem ec11169_2560_1_1266 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264) ec11169_2560_1_118 (ec11169_2560_1_1016 R) ec11169_2560_1_41 ec11169_2560_1_400 :=
  fun (R : Real) ↦ ec11169_2560_1_1052 R ec11169_2560_1_41 ec11169_2560_1_529 ec11169_2560_1_400 (ec11169_2560_1_1224 R)

private theorem ec11169_2560_1_1267 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240) ec11169_2560_1_137 (ec11169_2560_1_1023 i) ec11169_2560_1_21 ec11169_2560_1_397 :=
  fun (i : Real) ↦ ec11169_2560_1_1055 i ec11169_2560_1_21 ec11169_2560_1_529 ec11169_2560_1_397 (ec11169_2560_1_1223 i)

private theorem ec11169_2560_1_1268 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44064) ec11169_2560_1_217 (ec11169_2560_1_1021 R) ec11169_2560_1_79 ec11169_2560_1_551 :=
  fun (R : Real) ↦ ec11169_2560_1_1057 R ec11169_2560_1_79 ec11169_2560_1_529 ec11169_2560_1_551 (ec11169_2560_1_1226 R)

private theorem ec11169_2560_1_1269 :
    ∀ (c : Real) (C : Nat) (i R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16777336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16777336) ec11169_2560_1_409 (ec11169_2560_1_1265 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16777336) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16777336) ec11169_2560_1_409 (ec11169_2560_1_1265 c C i R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_409 d) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16777336) ec11169_2560_1_409 (ec11169_2560_1_1265 c C i R)

private theorem ec11169_2560_1_1271 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16777336) ec11169_2560_1_409 (ec11169_2560_1_1265 c C i R) ec11169_2560_1_409 (ec11169_2560_1_1265 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16777336) ec11169_2560_1_409 (ec11169_2560_1_1265 c C i R)

private theorem ec11169_2560_1_1272 :
    ∀ (c : Real) (C : Nat) (i R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16777336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16777336) ec11169_2560_1_409 (ec11169_2560_1_1265 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16777336) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16777336) ec11169_2560_1_409 (ec11169_2560_1_1265 c C i R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_409 d) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16777336) ec11169_2560_1_409 (ec11169_2560_1_1265 c C i R)

private theorem ec11169_2560_1_1273 :
    ∀ (c : Real) (C : Nat) (i R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16777336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16777336) ec11169_2560_1_409 (ec11169_2560_1_1265 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16777336) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16777336) ec11169_2560_1_409 (ec11169_2560_1_1265 c C i R) d t :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16777336) ec11169_2560_1_409 (ec11169_2560_1_1265 c C i R)

private theorem ec11169_2560_1_1274 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439576070553604) ec11169_2560_1_114 (ec11169_2560_1_1110 i) ec11169_2560_1_72 (ec11169_2560_1_993 i) :=
  fun (i : Real) ↦ ec11169_2560_1_1135 i ec11169_2560_1_72 (ec11169_2560_1_977 i) (ec11169_2560_1_993 i) (ec11169_2560_1_1134 i)

private theorem ec11169_2560_1_1275 :
    ∀ (c : Real) (C : Nat) (i R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1270 c C i R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1270 c C i R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1270 c C i R) (Nat.add k l) (Bool.or s t) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1270 c C i R)

private theorem ec11169_2560_1_1276 :
    ∀ (c : Real) (C : Nat) (i R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1270 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1270 c C i R) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1270 c C i R) (Nat.add k l) Bool.false :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2560_1_1270 c C i R)

private theorem ec11169_2560_1_1277 :
    ∀ (c : Real) (C : Nat) (i R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1270 c C i R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1270 c C i R) (Nat.mul (Nat.succ n) k) s :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1270 c C i R)

private theorem ec11169_2560_1_1278 :
    ∀ (c : Real) (C : Nat) (i R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1270 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1270 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1270 c C i R)

private theorem ec11169_2560_1_1279 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R) ec11169_2560_1_18 ec11169_2560_1_303 :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1088 c C R ec11169_2560_1_18 ec11169_2560_1_529 ec11169_2560_1_303 (ec11169_2560_1_1230 c C R)

private theorem ec11169_2560_1_1280 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → @LT.lt Real Real.instLT (ec11169_2560_1_797 c C) (ec11169_2560_1_998 i) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) ↦ ec11169_2560_1_958 c C (nat_lit 0) (ec11169_2560_1_998 i) (ec11169_2560_1_964 c C (nat_lit 0) (ec11169_2560_1_977 i) (ec11169_2560_1_1225 c C i genericMarker))

private theorem ec11169_2560_1_1281 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_977 i) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) ↦ ec11169_2560_1_967 c C (ec11169_2560_1_977 i) (ec11169_2560_1_962 c C) (ec11169_2560_1_1256 c C i genericMarker)

private theorem ec11169_2560_1_1284 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194306640) ec11169_2560_1_214 (ec11169_2560_1_1045 i) ec11169_2560_1_62 ec11169_2560_1_554 :=
  fun (i : Real) ↦ ec11169_2560_1_1094 i ec11169_2560_1_62 ec11169_2560_1_529 ec11169_2560_1_554 (ec11169_2560_1_1246 i)

private theorem ec11169_2560_1_1285 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R) ec11169_2560_1_71 (ec11169_2560_1_1005 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1144 c C R ec11169_2560_1_71 (ec11169_2560_1_1009 c C R) (ec11169_2560_1_1005 c C R) (ec11169_2560_1_1143 c C R)

private theorem ec11169_2560_1_1287 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec11169_2560_1_142 (ec11169_2560_1_1137 i) ec11169_2560_1_60 (ec11169_2560_1_1044 i) :=
  fun (i : Real) ↦ ec11169_2560_1_1157 i ec11169_2560_1_60 (ec11169_2560_1_972 i) (ec11169_2560_1_1044 i) (ec11169_2560_1_1168 i)

private theorem ec11169_2560_1_1288 :
    ∀ (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1157890052) ec11169_2560_1_110 (ec11169_2560_1_1141 C R) ec11169_2560_1_91 (ec11169_2560_1_1042 C R) :=
  fun (C : Nat) (R : Real) ↦ ec11169_2560_1_1169 C R ec11169_2560_1_91 (ec11169_2560_1_973 C R) (ec11169_2560_1_1042 C R) (ec11169_2560_1_1159 C R)

private theorem ec11169_2560_1_1289 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44064) ec11169_2560_1_217 (ec11169_2560_1_1021 R) ec11169_2560_1_4 ec11169_2560_1_326 :=
  fun (R : Real) ↦ ec11169_2560_1_1057 R ec11169_2560_1_4 ec11169_2560_1_184 ec11169_2560_1_326 (ec11169_2560_1_1268 R)

private theorem ec11169_2560_1_1290 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4616) ec11169_2560_1_144 (ec11169_2560_1_1140 R) ec11169_2560_1_89 (ec11169_2560_1_1043 R) :=
  fun (R : Real) ↦ ec11169_2560_1_1167 R ec11169_2560_1_89 (ec11169_2560_1_976 R) (ec11169_2560_1_1043 R) (ec11169_2560_1_1154 R)

private theorem ec11169_2560_1_1291 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27487790956548) ec11169_2560_1_138 (ec11169_2560_1_1142 i) ec11169_2560_1_78 (ec11169_2560_1_1017 i) :=
  fun (i : Real) ↦ ec11169_2560_1_1153 i ec11169_2560_1_78 (ec11169_2560_1_998 i) (ec11169_2560_1_1017 i) (ec11169_2560_1_1165 i)

private theorem ec11169_2560_1_1293 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i) ec11169_2560_1_16 ec11169_2560_1_339 :=
  fun (i : Real) ↦ ec11169_2560_1_1120 i ec11169_2560_1_16 (ec11169_2560_1_960 i) ec11169_2560_1_339 (ec11169_2560_1_1261 i)

private theorem ec11169_2560_1_1294 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439576066097164) ec11169_2560_1_116 (ec11169_2560_1_1084 i) ec11169_2560_1_1 ec11169_2560_1_343 :=
  fun (i : Real) ↦ ec11169_2560_1_1119 i ec11169_2560_1_1 (ec11169_2560_1_960 i) ec11169_2560_1_343 (ec11169_2560_1_1262 i)

private theorem ec11169_2560_1_1295 :
    ∀ (i : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i)) (ec11169_2560_1_960 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_128 ec11169_2560_1_16) :=
  fun (i : Real) ↦ ec11169_2560_1_1117 i ec11169_2560_1_16 (ec11169_2560_1_960 i) ec11169_2560_1_339 (ec11169_2560_1_1261 i)

private theorem ec11169_2560_1_1296 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec11169_2560_1_61 (ec11169_2560_1_1145 i) ec11169_2560_1_23 (ec11169_2560_1_1058 i) :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 84) ec11169_2560_1_61 (ec11169_2560_1_1145 i) ec11169_2560_1_23 (ec11169_2560_1_972 i) (ec11169_2560_1_1058 i) (ec11169_2560_1_1180 i)

private theorem ec11169_2560_1_1297 :
    ∀ (C : Nat) (R : Real), @Eq Real (ec11169_2560_1_1003 C R) (ec11169_2560_1_1033 C R) :=
  fun (C : Nat) (R : Real) ↦ ec11169_2560_1_981 R (ec11169_2560_1_607 C) (ec11169_2560_1_500 C) (ec11169_2560_1_1003 C R) (ec11169_2560_1_1033 C R) (ec11169_2560_1_1022 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec11169_2560_1_976 R) (nat_lit 100) (ec11169_2560_1_467 C) (ec11169_2560_1_1006 C R) (ec11169_2560_1_1019 C R)) (ec11169_2560_1_819 C)

private theorem ec11169_2560_1_1298 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → @LT.lt Real Real.instLT ec11169_2560_1_180 (ec11169_2560_1_998 i) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec11169_2560_1_180 (ec11169_2560_1_965 c C) (ec11169_2560_1_998 i) (ec11169_2560_1_957 c C) (ec11169_2560_1_1280 c C i genericMarker)

private theorem ec11169_2560_1_1299 :
    ∀ (c : Real) (C : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R)) ec11169_2560_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_133 (nat_lit 1)) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1069 c C R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115343360520)) (ec11169_2560_1_1279 c C R)

private theorem ec11169_2560_1_1300 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R) ec11169_2560_1_112 (ec11169_2560_1_1028 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1191 c C R ec11169_2560_1_112 (ec11169_2560_1_1009 c C R) (ec11169_2560_1_1028 c C R) (ec11169_2560_1_1190 c C R)

private theorem ec11169_2560_1_1302 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194306640) ec11169_2560_1_214 (ec11169_2560_1_1045 i) ec11169_2560_1_20 ec11169_2560_1_351 :=
  fun (i : Real) ↦ ec11169_2560_1_1094 i ec11169_2560_1_20 ec11169_2560_1_184 ec11169_2560_1_351 (ec11169_2560_1_1284 i)

private theorem ec11169_2560_1_1304 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1801439576070553604) ec11169_2560_1_114 (ec11169_2560_1_1110 i) ec11169_2560_1_35 ec11169_2560_1_315 :=
  fun (i : Real) ↦ ec11169_2560_1_1135 i ec11169_2560_1_35 (ec11169_2560_1_960 i) ec11169_2560_1_315 (ec11169_2560_1_1274 i)

private theorem ec11169_2560_1_1305 :
    ∀ (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 451700) ec11169_2560_1_131 (ec11169_2560_1_1176 C R) ec11169_2560_1_92 (ec11169_2560_1_1056 C R) :=
  fun (C : Nat) (R : Real) ↦ ec11169_2560_1_1205 C R ec11169_2560_1_92 (ec11169_2560_1_1006 C R) (ec11169_2560_1_1056 C R) (ec11169_2560_1_1206 C R)

private theorem ec11169_2560_1_1308 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R) ec11169_2560_1_126 (ec11169_2560_1_1151 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1216 c C R ec11169_2560_1_126 ec11169_2560_1_529 (ec11169_2560_1_1151 c C R) (ec11169_2560_1_1217 c C R)

private theorem ec11169_2560_1_1309 :
    ∀ (i : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i)) ec11169_2560_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_128 (nat_lit 1)) :=
  fun (i : Real) ↦ ec11169_2560_1_1117 i (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec11169_2560_1_1293 i)

private theorem ec11169_2560_1_1310 :
    ∀ (i : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439576066097164) ec11169_2560_1_116 (ec11169_2560_1_1084 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2560_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_116 (nat_lit 1)) :=
  fun (i : Real) ↦ ec11169_2560_1_1115 i (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1801439576066097164)) (ec11169_2560_1_1294 i)

private theorem ec11169_2560_1_1312 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R) ec11169_2560_1_32 ec11169_2560_1_570 :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1144 c C R ec11169_2560_1_32 (ec11169_2560_1_983 c C R) ec11169_2560_1_570 (ec11169_2560_1_1285 c C R)

private theorem ec11169_2560_1_1313 :
    ∀ (c : Real) (C : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R)) (ec11169_2560_1_983 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_149 ec11169_2560_1_32) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1146 c C R ec11169_2560_1_32 (ec11169_2560_1_983 c C R) ec11169_2560_1_570 (ec11169_2560_1_1285 c C R)

private theorem ec11169_2560_1_1315 :
    ∀ (i : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194306640) ec11169_2560_1_214 (ec11169_2560_1_1045 i)) ec11169_2560_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_214 (nat_lit 1)) :=
  fun (i : Real) ↦ ec11169_2560_1_1092 i (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194306640)) (ec11169_2560_1_1302 i)

private theorem ec11169_2560_1_1317 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27487790956548) ec11169_2560_1_138 (ec11169_2560_1_1142 i) ec11169_2560_1_28 ec11169_2560_1_277 :=
  fun (i : Real) ↦ ec11169_2560_1_1153 i ec11169_2560_1_28 (ec11169_2560_1_977 i) ec11169_2560_1_277 (ec11169_2560_1_1291 i)

private theorem ec11169_2560_1_1318 :
    ∀ (i : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1475739525896764129364) ec11169_2560_1_142 (ec11169_2560_1_1137 i) ec11169_2560_1_22 ec11169_2560_1_324 :=
  fun (i : Real) ↦ ec11169_2560_1_1157 i ec11169_2560_1_22 (ec11169_2560_1_997 i) ec11169_2560_1_324 (ec11169_2560_1_1287 i)

private theorem ec11169_2560_1_1319 :
    ∀ (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1157890052) ec11169_2560_1_110 (ec11169_2560_1_1141 C R) ec11169_2560_1_29 ec11169_2560_1_285 :=
  fun (C : Nat) (R : Real) ↦ ec11169_2560_1_1169 C R ec11169_2560_1_29 (ec11169_2560_1_989 C R) ec11169_2560_1_285 (ec11169_2560_1_1288 C R)

private theorem ec11169_2560_1_1320 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4616) ec11169_2560_1_144 (ec11169_2560_1_1140 R) ec11169_2560_1_7 ec11169_2560_1_274 :=
  fun (R : Real) ↦ ec11169_2560_1_1167 R ec11169_2560_1_7 (ec11169_2560_1_992 R) ec11169_2560_1_274 (ec11169_2560_1_1290 R)

private theorem ec11169_2560_1_1321 :
    ∀ (R : Real), @Eq Real (ec11169_2560_1_992 R) (ec11169_2560_1_976 R) :=
  fun (R : Real) ↦ ec11169_2560_1_981 R ec11169_2560_1_193 ec11169_2560_1_98 (ec11169_2560_1_992 R) (ec11169_2560_1_976 R) (ec11169_2560_1_1011 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec11169_2560_1_988 R) (ec11169_2560_1_976 R) (ec11169_2560_1_988 R) (ec11169_2560_1_982 R ec11169_2560_1_98 (ec11169_2560_1_988 R) ec11169_2560_1_98 (ec11169_2560_1_988 R) (ec11169_2560_1_986 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec11169_2560_1_98) (ec11169_2560_1_1007 R)) (ec11169_2560_1_986 R)) ec11169_2560_1_555

private theorem ec11169_2560_1_1322 :
    ∀ (i : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439576070553604) ec11169_2560_1_114 (ec11169_2560_1_1110 i)) ec11169_2560_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_114 (nat_lit 1)) :=
  fun (i : Real) ↦ ec11169_2560_1_1131 i (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1801439576070553604)) (ec11169_2560_1_1304 i)

private theorem ec11169_2560_1_1324 :
    ∀ (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4716) ec11169_2560_1_249 (ec11169_2560_1_1227 C R) ec11169_2560_1_145 (ec11169_2560_1_1166 C R) :=
  fun (C : Nat) (R : Real) ↦ ec11169_2560_1_1235 C R ec11169_2560_1_145 (ec11169_2560_1_980 C R) (ec11169_2560_1_1166 C R) (ec11169_2560_1_1233 C R)

private theorem ec11169_2560_1_1325 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R) ec11169_2560_1_69 ec11169_2560_1_636 :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1191 c C R ec11169_2560_1_69 (ec11169_2560_1_983 c C R) ec11169_2560_1_636 (ec11169_2560_1_1300 c C R)

private theorem ec11169_2560_1_1329 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R) ec11169_2560_1_122 (ec11169_2560_1_1149 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1247 c C R ec11169_2560_1_122 (ec11169_2560_1_1026 c C R) (ec11169_2560_1_1149 c C R) (ec11169_2560_1_1248 c C R)

private theorem ec11169_2560_1_1331 :
    ∀ (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 451700) ec11169_2560_1_131 (ec11169_2560_1_1176 C R) ec11169_2560_1_11 ec11169_2560_1_329 :=
  fun (C : Nat) (R : Real) ↦ ec11169_2560_1_1205 C R ec11169_2560_1_11 (ec11169_2560_1_1003 C R) ec11169_2560_1_329 (ec11169_2560_1_1305 C R)

private theorem ec11169_2560_1_1333 :
    ∀ (i : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27487790956548) ec11169_2560_1_138 (ec11169_2560_1_1142 i)) ec11169_2560_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_138 (nat_lit 1)) :=
  fun (i : Real) ↦ ec11169_2560_1_1173 i (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27487790956548)) (ec11169_2560_1_1317 i)

private theorem ec11169_2560_1_1335 :
    ∀ (C : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1157890052) ec11169_2560_1_110 (ec11169_2560_1_1141 C R)) ec11169_2560_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_110 (nat_lit 1)) :=
  fun (C : Nat) (R : Real) ↦ ec11169_2560_1_1171 C R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1157890052)) (ec11169_2560_1_1319 C R)

private theorem ec11169_2560_1_1336 :
    ∀ (i : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1112 i) (Nat.add (nat_lit 0) ec11169_2560_1_258) Bool.true :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1112 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_98 (nat_lit 0) ec11169_2560_1_258 (ec11169_2560_1_1129 i) (ec11169_2560_1_1309 i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec11169_2560_1_1339 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R) ec11169_2560_1_83 (ec11169_2560_1_1127 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1216 c C R ec11169_2560_1_83 ec11169_2560_1_184 (ec11169_2560_1_1127 c C R) (ec11169_2560_1_1308 c C R)

private theorem ec11169_2560_1_1340 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R) ec11169_2560_1_34 ec11169_2560_1_284 :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1191 c C R ec11169_2560_1_34 ec11169_2560_1_529 ec11169_2560_1_284 (ec11169_2560_1_1325 c C R)

private theorem ec11169_2560_1_1342 :
    ∀ (c : Real) (C : Nat) (i R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_638 d) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R)

private theorem ec11169_2560_1_1343 :
    ∀ (c : Real) (C : Nat) (i R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) d t :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R)

private theorem ec11169_2560_1_1344 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R)

private theorem ec11169_2560_1_1345 :
    ∀ (c : Real) (C : Nat) (i R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_638 d) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R)

private theorem ec11169_2560_1_1347 :
    ∀ (c : Real) (C : Nat) (i R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.mul (Nat.succ n) k) s :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1346 c C i R)

private theorem ec11169_2560_1_1348 :
    ∀ (c : Real) (C : Nat) (i R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add k l) (Bool.or s t) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1346 c C i R)

private theorem ec11169_2560_1_1349 :
    ∀ (c : Real) (C : Nat) (i R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1346 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1346 c C i R) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add k l) Bool.false :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2560_1_1346 c C i R)

private theorem ec11169_2560_1_1350 :
    ∀ (c : Real) (C : Nat) (i R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1346 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1346 c C i R) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add k l) Bool.false :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2560_1_1346 c C i R)

private theorem ec11169_2560_1_1351 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1346 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2560_1_1346 c C i R)

private theorem ec11169_2560_1_1352 :
    ∀ (c : Real) (C : Nat) (i R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1346 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1346 c C i R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add k l) Bool.true :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1346 c C i R)

private theorem ec11169_2560_1_1353 :
    ∀ (c : Real) (C : Nat) (i R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1346 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1346 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1346 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_2560_1_1346 c C i R)

private theorem ec11169_2560_1_1354 :
    ∀ (c : Real) (C : Nat) (i R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1346 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1346 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1346 c C i R)

private theorem ec11169_2560_1_1355 :
    ∀ (c : Real) (C : Nat) (i R y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1346 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1346 c C i R) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add k l) Bool.false :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1349 c C i R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec11169_2560_1_1356 :
    ∀ (c : Real) (C : Nat) (i R : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1346 c C i R) ec11169_2560_1_529 ec11169_2560_1_693 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1346 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2560_1_529) (Nat.mul n ec11169_2560_1_693) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_1346 c C i R) ec11169_2560_1_529 ec11169_2560_1_693

private theorem ec11169_2560_1_1358 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R)

private theorem ec11169_2560_1_1359 :
    ∀ (c : Real) (C : Nat) (i R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) d t :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R)

private theorem ec11169_2560_1_1360 :
    ∀ (c : Real) (C : Nat) (i R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_629 d) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R)

private theorem ec11169_2560_1_1362 :
    ∀ (c : Real) (C : Nat) (i R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_629 d) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R)

private theorem ec11169_2560_1_1363 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2560_1_1361 c C i R)

private theorem ec11169_2560_1_1364 :
    ∀ (c : Real) (C : Nat) (i R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add k l) Bool.false :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2560_1_1361 c C i R)

private theorem ec11169_2560_1_1365 :
    ∀ (c : Real) (C : Nat) (i R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add k l) (Bool.or s t) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1361 c C i R)

private theorem ec11169_2560_1_1366 :
    ∀ (c : Real) (C : Nat) (i R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1361 c C i R)

private theorem ec11169_2560_1_1367 :
    ∀ (c : Real) (C : Nat) (i R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2560_1_1361 c C i R)

private theorem ec11169_2560_1_1368 :
    ∀ (c : Real) (C : Nat) (i R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add k l) Bool.false :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec11169_2560_1_1361 c C i R)

private theorem ec11169_2560_1_1369 :
    ∀ (c : Real) (C : Nat) (i R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add k l) Bool.false :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2560_1_1361 c C i R)

private theorem ec11169_2560_1_1370 :
    ∀ (c : Real) (C : Nat) (i R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_2560_1_1361 c C i R)

private theorem ec11169_2560_1_1371 :
    ∀ (c : Real) (C : Nat) (i R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add k l) Bool.true :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1361 c C i R)

private theorem ec11169_2560_1_1372 :
    ∀ (c : Real) (C : Nat) (i R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.mul (Nat.succ n) k) s :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1361 c C i R)

private theorem ec11169_2560_1_1373 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16777336) ec11169_2560_1_409 (ec11169_2560_1_1265 c C i R)) (ec11169_2560_1_972 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_409 ec11169_2560_1_325) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1269 c C i R ec11169_2560_1_325 (ec11169_2560_1_972 i) (ec11169_2560_1_1241 c C i R) (ec11169_2560_1_1271 c C i R)

private theorem ec11169_2560_1_1374 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16777336) ec11169_2560_1_409 (ec11169_2560_1_1265 c C i R) ec11169_2560_1_325 (ec11169_2560_1_1241 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1273 c C i R ec11169_2560_1_325 (ec11169_2560_1_972 i) (ec11169_2560_1_1241 c C i R) (ec11169_2560_1_1271 c C i R)

private theorem ec11169_2560_1_1375 :
    ∀ (c : Real) (C : Nat) (i R : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2560_1_529) ec11169_2560_1_649 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2560_1_529)) (Nat.mul n ec11169_2560_1_649) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1366 c C i R ec11169_2560_1_529 ec11169_2560_1_649

private theorem ec11169_2560_1_1376 :
    ∀ (c : Real) (C : Nat) (i R : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) ec11169_2560_1_98 ec11169_2560_1_635 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2560_1_98) (Nat.mul n ec11169_2560_1_635) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_1361 c C i R) ec11169_2560_1_98 ec11169_2560_1_635

private theorem ec11169_2560_1_1377 :
    ∀ (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4716) ec11169_2560_1_249 (ec11169_2560_1_1227 C R) ec11169_2560_1_59 (ec11169_2560_1_1049 C R) :=
  fun (C : Nat) (R : Real) ↦ ec11169_2560_1_1235 C R ec11169_2560_1_59 (ec11169_2560_1_992 R) (ec11169_2560_1_1049 C R) (ec11169_2560_1_1324 C R)

private theorem ec11169_2560_1_1378 :
    ∀ (c : Real) (C : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R)) ec11169_2560_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_222 (nat_lit 1)) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1187 c C R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11534336120)) (ec11169_2560_1_1340 c C R)

private theorem ec11169_2560_1_1379 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R) ec11169_2560_1_74 (ec11169_2560_1_1128 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1247 c C R ec11169_2560_1_74 ec11169_2560_1_529 (ec11169_2560_1_1128 c C R) (ec11169_2560_1_1329 c C R)

private theorem ec11169_2560_1_1380 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R) ec11169_2560_1_24 (ec11169_2560_1_1077 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1216 c C R ec11169_2560_1_24 ec11169_2560_1_98 (ec11169_2560_1_1077 c C R) (ec11169_2560_1_1339 c C R)

private theorem ec11169_2560_1_1381 :
    ∀ (c : Real) (C : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R)) ec11169_2560_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_252 ec11169_2560_1_24) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1215 c C R ec11169_2560_1_24 ec11169_2560_1_98 (ec11169_2560_1_1077 c C R) (ec11169_2560_1_1339 c C R)

private theorem ec11169_2560_1_1382 :
    ∀ (C : Nat) (R : Real), @Eq Real (ec11169_2560_1_984 C R) (ec11169_2560_1_1003 C R) :=
  fun (C : Nat) (R : Real) ↦ ec11169_2560_1_981 R (ec11169_2560_1_586 C) (ec11169_2560_1_607 C) (ec11169_2560_1_984 C R) (ec11169_2560_1_1003 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec11169_2560_1_985 R (ec11169_2560_1_586 C)) (ec11169_2560_1_984 C R) (ec11169_2560_1_1020 C R) (ec11169_2560_1_982 R (ec11169_2560_1_586 C) (ec11169_2560_1_988 R) (ec11169_2560_1_668 C) (ec11169_2560_1_1020 C R) (ec11169_2560_1_986 R) (ec11169_2560_1_591 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec11169_2560_1_586 C) (ec11169_2560_1_988 R) ec11169_2560_1_98 (ec11169_2560_1_988 R) (ec11169_2560_1_1007 R))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec11169_2560_1_586 C) (ec11169_2560_1_976 R) (ec11169_2560_1_668 C) (ec11169_2560_1_988 R) (ec11169_2560_1_1020 C R) (ec11169_2560_1_591 C) (ec11169_2560_1_986 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec11169_2560_1_586 C) ec11169_2560_1_98 (ec11169_2560_1_988 R) (ec11169_2560_1_988 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec11169_2560_1_988 R))))) (ec11169_2560_1_1022 C R) (ec11169_2560_1_512 C)

private theorem ec11169_2560_1_1383 :
    ∀ (C : Nat) (R : Real), @Eq Real (ec11169_2560_1_1006 C R) (ec11169_2560_1_1104 C R) :=
  fun (C : Nat) (R : Real) ↦ ec11169_2560_1_981 R (ec11169_2560_1_467 C) (ec11169_2560_1_396 C) (ec11169_2560_1_1006 C R) (ec11169_2560_1_1104 C R) (ec11169_2560_1_1019 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec11169_2560_1_976 R) (ec11169_2560_1_51 C) ec11169_2560_1_193 (ec11169_2560_1_980 C R) (ec11169_2560_1_992 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec11169_2560_1_985 R (ec11169_2560_1_51 C)) (ec11169_2560_1_980 C R) (ec11169_2560_1_1010 C R) (ec11169_2560_1_982 R (ec11169_2560_1_51 C) (ec11169_2560_1_988 R) (ec11169_2560_1_485 C) (ec11169_2560_1_1010 C R) (ec11169_2560_1_986 R) (ec11169_2560_1_77 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec11169_2560_1_976 R) ec11169_2560_1_98 (ec11169_2560_1_485 C) (ec11169_2560_1_485 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec11169_2560_1_485 C)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec11169_2560_1_51 C) (ec11169_2560_1_976 R) (ec11169_2560_1_485 C) (ec11169_2560_1_988 R) (ec11169_2560_1_1010 C R) (ec11169_2560_1_77 C) (ec11169_2560_1_986 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec11169_2560_1_976 R) (ec11169_2560_1_485 C) ec11169_2560_1_98 (ec11169_2560_1_485 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec11169_2560_1_485 C))))) (ec11169_2560_1_1011 R)) (ec11169_2560_1_117 C)

private theorem ec11169_2560_1_1384 :
    ∀ (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4716) ec11169_2560_1_249 (ec11169_2560_1_1227 C R) ec11169_2560_1_48 ec11169_2560_1_335 :=
  fun (C : Nat) (R : Real) ↦ ec11169_2560_1_1235 C R ec11169_2560_1_48 (ec11169_2560_1_1006 C R) ec11169_2560_1_335 (ec11169_2560_1_1377 C R)

private theorem ec11169_2560_1_1385 :
    ∀ (c : Real) (C : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R)) ec11169_2560_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_241 ec11169_2560_1_14) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1244 c C R ec11169_2560_1_14 ec11169_2560_1_98 (ec11169_2560_1_1082 c C R) (ec11169_2560_1_1379 c C R)

private theorem ec11169_2560_1_1386 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R) ec11169_2560_1_14 (ec11169_2560_1_1082 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1247 c C R ec11169_2560_1_14 ec11169_2560_1_98 (ec11169_2560_1_1082 c C R) (ec11169_2560_1_1379 c C R)

private theorem ec11169_2560_1_1387 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16777336) ec11169_2560_1_409 (ec11169_2560_1_1265 c C i R) ec11169_2560_1_223 (ec11169_2560_1_1209 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1273 c C i R ec11169_2560_1_223 (ec11169_2560_1_997 i) (ec11169_2560_1_1209 c C i R) (ec11169_2560_1_1374 c C i R)

private theorem ec11169_2560_1_1388 :
    ∀ (i : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1112 i) (Nat.add ec11169_2560_1_522 ec11169_2560_1_424) Bool.false :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2560_1_1112 i) (ec11169_2560_1_974 i) (ec11169_2560_1_961 i) ec11169_2560_1_522 ec11169_2560_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_2560_1_1112 i) ec11169_2560_1_98 (ec11169_2560_1_960 i) ec11169_2560_1_208 ec11169_2560_1_352 (ec11169_2560_1_1114 i (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec11169_2560_1_1293 i)) (ec11169_2560_1_1114 i ec11169_2560_1_16 (ec11169_2560_1_960 i) ec11169_2560_1_339 (ec11169_2560_1_1261 i))) (ec11169_2560_1_1117 i ec11169_2560_1_90 (ec11169_2560_1_961 i) (ec11169_2560_1_996 i) (ec11169_2560_1_1113 i)) (ec11169_2560_1_968 i)

private theorem ec11169_2560_1_1389 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16777336) ec11169_2560_1_409 (ec11169_2560_1_1265 c C i R) ec11169_2560_1_111 (ec11169_2560_1_1139 c C R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1273 c C i R ec11169_2560_1_111 (ec11169_2560_1_977 i) (ec11169_2560_1_1139 c C R) (ec11169_2560_1_1387 c C i R)

private theorem ec11169_2560_1_1390 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16777336) ec11169_2560_1_409 (ec11169_2560_1_1265 c C i R) ec11169_2560_1_64 (ec11169_2560_1_1086 C R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1273 c C i R ec11169_2560_1_64 (ec11169_2560_1_965 c C) (ec11169_2560_1_1086 C R) (ec11169_2560_1_1389 c C i R)

private theorem ec11169_2560_1_1391 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) ec11169_2560_1_628 (ec11169_2560_1_1337 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1343 c C i R ec11169_2560_1_628 (ec11169_2560_1_51 C) (ec11169_2560_1_1337 c C i R) (ec11169_2560_1_1344 c C i R)

private theorem ec11169_2560_1_1392 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) ec11169_2560_1_614 (ec11169_2560_1_1338 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1359 c C i R ec11169_2560_1_614 (ec11169_2560_1_980 C R) (ec11169_2560_1_1338 c C i R) (ec11169_2560_1_1358 c C i R)

private theorem ec11169_2560_1_1393 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16777336) ec11169_2560_1_409 (ec11169_2560_1_1265 c C i R) ec11169_2560_1_12 (ec11169_2560_1_1014 R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1273 c C i R ec11169_2560_1_12 (ec11169_2560_1_586 C) (ec11169_2560_1_1014 R) (ec11169_2560_1_1390 c C i R)

private theorem ec11169_2560_1_1394 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2560_1_977 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2560_1_972 i)) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec11169_2560_1_977 i) (ec11169_2560_1_972 i) (ec11169_2560_1_53 (nat_lit 0) (nat_lit 0) (ec11169_2560_1_960 i) (ec11169_2560_1_961 i) (ec11169_2560_1_1257 c C i genericMarker) (ec11169_2560_1_1118 i (ec11169_2560_1_366 ec11169_2560_1_630) (ec11169_2560_1_960 i) (ec11169_2560_1_961 i) ec11169_2560_1_305 ec11169_2560_1_413 (ec11169_2560_1_1295 i) (ec11169_2560_1_1263 i) (nat_lit 0) ((by decide +kernel)) (ec11169_2560_1_1133 i ec11169_2560_1_630 Bool.true Bool.false (ec11169_2560_1_1336 i) (ec11169_2560_1_1388 i)))) (ec11169_2560_1_1281 c C i genericMarker)

private theorem ec11169_2560_1_1395 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec11169_2560_1_960 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec11169_2560_1_961 i)) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) ↦ ec11169_2560_1_88 (nat_lit 0) (ec11169_2560_1_960 i) (ec11169_2560_1_961 i) (ec11169_2560_1_1257 c C i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i) (Nat.add ec11169_2560_1_630 ec11169_2560_1_350) (ec11169_2560_1_960 i) (ec11169_2560_1_961 i) ec11169_2560_1_305 ec11169_2560_1_413 (ec11169_2560_1_1295 i) (ec11169_2560_1_1263 i) (nat_lit 0) ((by decide +kernel)) Bool.false (ec11169_2560_1_1124 i ec11169_2560_1_630 ec11169_2560_1_350 Bool.false Bool.false (ec11169_2560_1_1388 i) (ec11169_2560_1_1123 i ec11169_2560_1_139 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_258 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec11169_2560_1_1112 i) ec11169_2560_1_98 ec11169_2560_1_258 (ec11169_2560_1_1309 i)) (ec11169_2560_1_1126 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4) ec11169_2560_1_46 ec11169_2560_1_355 (Nat.add (nat_lit 0) ec11169_2560_1_75) ec11169_2560_1_139 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_46 (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4) ec11169_2560_1_46 ec11169_2560_1_355 (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) ec11169_2560_1_465) ec11169_2560_1_481 (nat_lit 0) ((by decide +kernel)) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec11169_2560_1_470 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_98 (nat_lit 0) ec11169_2560_1_75 ec11169_2560_1_481 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4) ec11169_2560_1_46 ec11169_2560_1_355 (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) ec11169_2560_1_465) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))

private theorem ec11169_2560_1_1396 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) ec11169_2560_1_618 (ec11169_2560_1_1332 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1343 c C i R ec11169_2560_1_618 (ec11169_2560_1_980 C R) (ec11169_2560_1_1332 c C i R) (ec11169_2560_1_1391 c C i R)

private theorem ec11169_2560_1_1397 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R)) (ec11169_2560_1_980 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_638 ec11169_2560_1_618) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1342 c C i R ec11169_2560_1_618 (ec11169_2560_1_980 C R) (ec11169_2560_1_1332 c C i R) (ec11169_2560_1_1391 c C i R)

private theorem ec11169_2560_1_1398 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) ec11169_2560_1_601 (ec11169_2560_1_1334 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1359 c C i R ec11169_2560_1_601 (ec11169_2560_1_970 C R) (ec11169_2560_1_1334 c C i R) (ec11169_2560_1_1392 c C i R)

private theorem ec11169_2560_1_1399 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2560_1_975 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false R) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec11169_2560_1_975 i) R a ((ec11169_2560_1_1025 i).1 (ec11169_2560_1_1118 i (ec11169_2560_1_366 ec11169_2560_1_712) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_961 i) (nat_lit 0) ec11169_2560_1_413 (ec11169_2560_1_1126 i) (ec11169_2560_1_1263 i) (nat_lit 0) ((by decide +kernel)) (ec11169_2560_1_1133 i ec11169_2560_1_712 Bool.true Bool.false (ec11169_2560_1_1336 i) (ec11169_2560_1_1124 i ec11169_2560_1_423 ec11169_2560_1_630 Bool.false Bool.false (ec11169_2560_1_1123 i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_960 i) (nat_lit 0) ec11169_2560_1_305 (ec11169_2560_1_1129 i) (ec11169_2560_1_1295 i) (ec11169_2560_1_1264 c C i genericMarker)) (ec11169_2560_1_1388 i)))))

private theorem ec11169_2560_1_1400 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) ec11169_2560_1_605 (ec11169_2560_1_1328 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1343 c C i R ec11169_2560_1_605 (ec11169_2560_1_979 C R) (ec11169_2560_1_1328 c C i R) (ec11169_2560_1_1396 c C i R)

private theorem ec11169_2560_1_1401 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) ec11169_2560_1_592 (ec11169_2560_1_1330 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1359 c C i R ec11169_2560_1_592 (ec11169_2560_1_1001 i) (ec11169_2560_1_1330 c C i R) (ec11169_2560_1_1398 c C i R)

private theorem ec11169_2560_1_1402 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) ec11169_2560_1_595 (ec11169_2560_1_1326 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1343 c C i R ec11169_2560_1_595 (ec11169_2560_1_467 C) (ec11169_2560_1_1326 c C i R) (ec11169_2560_1_1400 c C i R)

private theorem ec11169_2560_1_1403 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) ec11169_2560_1_574 (ec11169_2560_1_1327 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1359 c C i R ec11169_2560_1_574 c (ec11169_2560_1_1327 c C i R) (ec11169_2560_1_1401 c C i R)

private theorem ec11169_2560_1_1404 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) ec11169_2560_1_578 (ec11169_2560_1_1316 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1343 c C i R ec11169_2560_1_578 (ec11169_2560_1_1001 i) (ec11169_2560_1_1316 c C i R) (ec11169_2560_1_1402 c C i R)

private theorem ec11169_2560_1_1405 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) ec11169_2560_1_558 (ec11169_2560_1_1323 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1359 c C i R ec11169_2560_1_558 (ec11169_2560_1_976 R) (ec11169_2560_1_1323 c C i R) (ec11169_2560_1_1403 c C i R)

private theorem ec11169_2560_1_1406 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) ec11169_2560_1_561 (ec11169_2560_1_1311 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1343 c C i R ec11169_2560_1_561 (ec11169_2560_1_607 C) (ec11169_2560_1_1311 c C i R) (ec11169_2560_1_1404 c C i R)

private theorem ec11169_2560_1_1407 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R)) (ec11169_2560_1_983 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_629 ec11169_2560_1_543) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1362 c C i R ec11169_2560_1_543 (ec11169_2560_1_983 c C R) (ec11169_2560_1_1314 c C i R) (ec11169_2560_1_1405 c C i R)

private theorem ec11169_2560_1_1408 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) ec11169_2560_1_543 (ec11169_2560_1_1314 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1359 c C i R ec11169_2560_1_543 (ec11169_2560_1_983 c C R) (ec11169_2560_1_1314 c C i R) (ec11169_2560_1_1405 c C i R)

private theorem ec11169_2560_1_1409 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) ec11169_2560_1_550 (ec11169_2560_1_1306 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1343 c C i R ec11169_2560_1_550 (ec11169_2560_1_976 R) (ec11169_2560_1_1306 c C i R) (ec11169_2560_1_1406 c C i R)

private theorem ec11169_2560_1_1410 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) ec11169_2560_1_525 (ec11169_2560_1_1307 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1359 c C i R ec11169_2560_1_525 (ec11169_2560_1_984 C R) (ec11169_2560_1_1307 c C i R) (ec11169_2560_1_1408 c C i R)

private theorem ec11169_2560_1_1411 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) ec11169_2560_1_523 (ec11169_2560_1_1303 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1343 c C i R ec11169_2560_1_523 (ec11169_2560_1_586 C) (ec11169_2560_1_1303 c C i R) (ec11169_2560_1_1409 c C i R)

private theorem ec11169_2560_1_1412 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) ec11169_2560_1_510 (ec11169_2560_1_1301 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1359 c C i R ec11169_2560_1_510 (ec11169_2560_1_989 C R) (ec11169_2560_1_1301 c C i R) (ec11169_2560_1_1410 c C i R)

private theorem ec11169_2560_1_1413 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) ec11169_2560_1_508 (ec11169_2560_1_1292 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1343 c C i R ec11169_2560_1_508 (ec11169_2560_1_984 C R) (ec11169_2560_1_1292 c C i R) (ec11169_2560_1_1411 c C i R)

private theorem ec11169_2560_1_1414 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) ec11169_2560_1_493 (ec11169_2560_1_1286 c C R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1359 c C i R ec11169_2560_1_493 (ec11169_2560_1_998 i) (ec11169_2560_1_1286 c C R) (ec11169_2560_1_1412 c C i R)

private theorem ec11169_2560_1_1415 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) ec11169_2560_1_488 (ec11169_2560_1_1283 c C i R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1343 c C i R ec11169_2560_1_488 (ec11169_2560_1_989 C R) (ec11169_2560_1_1283 c C i R) (ec11169_2560_1_1413 c C i R)

private theorem ec11169_2560_1_1416 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) ec11169_2560_1_442 (ec11169_2560_1_1282 c C R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1359 c C i R ec11169_2560_1_442 (ec11169_2560_1_965 c C) (ec11169_2560_1_1282 c C R) (ec11169_2560_1_1414 c C i R)

private theorem ec11169_2560_1_1417 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) ec11169_2560_1_436 (ec11169_2560_1_1260 c C R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1343 c C i R ec11169_2560_1_436 (ec11169_2560_1_998 i) (ec11169_2560_1_1260 c C R) (ec11169_2560_1_1415 c C i R)

private theorem ec11169_2560_1_1418 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) ec11169_2560_1_410 (ec11169_2560_1_1259 C R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1359 c C i R ec11169_2560_1_410 (ec11169_2560_1_1009 c C R) (ec11169_2560_1_1259 C R) (ec11169_2560_1_1416 c C i R)

private theorem ec11169_2560_1_1419 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) ec11169_2560_1_395 (ec11169_2560_1_1243 C R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1343 c C i R ec11169_2560_1_395 (ec11169_2560_1_965 c C) (ec11169_2560_1_1243 C R) (ec11169_2560_1_1417 c C i R)

private theorem ec11169_2560_1_1420 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R)) (ec11169_2560_1_973 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_629 ec11169_2560_1_293) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1362 c C i R ec11169_2560_1_293 (ec11169_2560_1_973 C R) (ec11169_2560_1_1228 C R) (ec11169_2560_1_1418 c C i R)

private theorem ec11169_2560_1_1421 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) ec11169_2560_1_293 (ec11169_2560_1_1228 C R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1359 c C i R ec11169_2560_1_293 (ec11169_2560_1_973 C R) (ec11169_2560_1_1228 C R) (ec11169_2560_1_1418 c C i R)

private theorem ec11169_2560_1_1422 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) ec11169_2560_1_283 (ec11169_2560_1_1207 C R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1343 c C i R ec11169_2560_1_283 (ec11169_2560_1_992 R) (ec11169_2560_1_1207 C R) (ec11169_2560_1_1419 c C i R)

private theorem ec11169_2560_1_1423 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) ec11169_2560_1_243 (ec11169_2560_1_1181 C R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1359 c C i R ec11169_2560_1_243 (ec11169_2560_1_992 R) (ec11169_2560_1_1181 C R) (ec11169_2560_1_1421 c C i R)

private theorem ec11169_2560_1_1424 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) ec11169_2560_1_257 (ec11169_2560_1_1122 C R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1343 c C i R ec11169_2560_1_257 (ec11169_2560_1_1006 C R) (ec11169_2560_1_1122 C R) (ec11169_2560_1_1422 c C i R)

private theorem ec11169_2560_1_1425 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) ec11169_2560_1_141 (ec11169_2560_1_1053 C R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1359 c C i R ec11169_2560_1_141 (ec11169_2560_1_1006 C R) (ec11169_2560_1_1053 C R) (ec11169_2560_1_1423 c C i R)

private theorem ec11169_2560_1_1426 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R)) ec11169_2560_1_529 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_638 ec11169_2560_1_147) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1342 c C i R ec11169_2560_1_147 ec11169_2560_1_529 (ec11169_2560_1_1067 C R) (ec11169_2560_1_1424 c C i R)

private theorem ec11169_2560_1_1427 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) ec11169_2560_1_147 (ec11169_2560_1_1067 C R) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1343 c C i R ec11169_2560_1_147 ec11169_2560_1_529 (ec11169_2560_1_1067 C R) (ec11169_2560_1_1424 c C i R)

private theorem ec11169_2560_1_1428 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) ec11169_2560_1_65 ec11169_2560_1_643 :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1359 c C i R ec11169_2560_1_65 (ec11169_2560_1_1003 C R) ec11169_2560_1_643 (ec11169_2560_1_1425 c C i R)

private theorem ec11169_2560_1_1429 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) ec11169_2560_1_68 ec11169_2560_1_552 :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1343 c C i R ec11169_2560_1_68 (ec11169_2560_1_1003 C R) ec11169_2560_1_552 (ec11169_2560_1_1427 c C i R)

private theorem ec11169_2560_1_1430 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_972 i) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 240) ec11169_2560_1_137 (ec11169_2560_1_1023 i) (Nat.add ec11169_2560_1_308 ec11169_2560_1_739) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_972 i) (nat_lit 0) (ec11169_2560_1_182 ec11169_2560_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_2560_1_1065 i)) (ec11169_2560_1_1064 i ec11169_2560_1_56 (ec11169_2560_1_972 i) ec11169_2560_1_662 (ec11169_2560_1_1051 i)) (nat_lit 0) ((by decide +kernel)) (ec11169_2560_1_1074 i ec11169_2560_1_308 ec11169_2560_1_739 Bool.false Bool.true (ec11169_2560_1_1098 i ec11169_2560_1_184 (nat_lit 0) ec11169_2560_1_228 (ec11169_2560_1_1075 i) (ec11169_2560_1_1054 i (nat_lit 1) ec11169_2560_1_184 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 240)) (ec11169_2560_1_1267 i)) ec11169_2560_1_362) (ec11169_2560_1_1074 i ec11169_2560_1_468 ec11169_2560_1_640 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1065 i) ec11169_2560_1_422 Bool.false (nat_lit 57) (ec11169_2560_1_1098 i ec11169_2560_1_529 (nat_lit 0) ec11169_2560_1_344 (ec11169_2560_1_1075 i) (ec11169_2560_1_1054 i ec11169_2560_1_21 ec11169_2560_1_529 ec11169_2560_1_397 (ec11169_2560_1_1223 i)) ec11169_2560_1_954)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1065 i) (ec11169_2560_1_221 ec11169_2560_1_544) (ec11169_2560_1_972 i) ec11169_2560_1_545 ec11169_2560_1_389 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_2560_1_1065 i) ec11169_2560_1_184 ec11169_2560_1_544 ec11169_2560_1_209 ec11169_2560_1_370 (ec11169_2560_1_1064 i (nat_lit 1) ec11169_2560_1_184 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 240)) (ec11169_2560_1_1267 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1065 i) ec11169_2560_1_529 ec11169_2560_1_309 (nat_lit 58) (ec11169_2560_1_1064 i ec11169_2560_1_21 ec11169_2560_1_529 ec11169_2560_1_397 (ec11169_2560_1_1223 i)))) (ec11169_2560_1_1054 i ec11169_2560_1_56 (ec11169_2560_1_972 i) ec11169_2560_1_662 (ec11169_2560_1_1051 i)) (ec11169_2560_1_53 (nat_lit 58) (nat_lit 0) ec11169_2560_1_98 (ec11169_2560_1_961 i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1801439576066097160) ec11169_2560_1_84 (ec11169_2560_1_991 i) (Nat.add ec11169_2560_1_502 ec11169_2560_1_365) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 288230376151711744) ec11169_2560_1_98) (ec11169_2560_1_961 i) (Nat.mul (nat_lit 288230376151711744) ec11169_2560_1_115) (ec11169_2560_1_106 ec11169_2560_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_1035 i) ec11169_2560_1_98 ec11169_2560_1_115 (nat_lit 288230376151711744) (ec11169_2560_1_1255 i)) (ec11169_2560_1_1036 i ec11169_2560_1_30 (ec11169_2560_1_961 i) ec11169_2560_1_347 (ec11169_2560_1_1032 i)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1035 i) ec11169_2560_1_502 ec11169_2560_1_365 Bool.true Bool.true (ec11169_2560_1_1046 i ec11169_2560_1_160 (ec11169_2560_1_961 i) ec11169_2560_1_215 ec11169_2560_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1035 i) ec11169_2560_1_98 ec11169_2560_1_136 (nat_lit 450359894016524289) (ec11169_2560_1_1036 i (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1801439576066097160)) (ec11169_2560_1_1201 i))) (ec11169_2560_1_1039 i ec11169_2560_1_30 (ec11169_2560_1_961 i) ec11169_2560_1_347 (ec11169_2560_1_1032 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1801439576066097164) ec11169_2560_1_116 (ec11169_2560_1_1084 i) (Nat.add ec11169_2560_1_533 ec11169_2560_1_625) ec11169_2560_1_160 (ec11169_2560_1_961 i) (Nat.mul (nat_lit 450359894016524289) ec11169_2560_1_242) (ec11169_2560_1_188 ec11169_2560_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_1116 i) ec11169_2560_1_98 ec11169_2560_1_242 (nat_lit 450359894016524289) (ec11169_2560_1_1121 i (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1801439576066097164)) (ec11169_2560_1_1294 i))) (ec11169_2560_1_1115 i ec11169_2560_1_86 (ec11169_2560_1_961 i) (ec11169_2560_1_994 i) (ec11169_2560_1_1111 i)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1116 i) ec11169_2560_1_533 ec11169_2560_1_625 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1116 i) ec11169_2560_1_169 (ec11169_2560_1_960 i) ec11169_2560_1_348 ec11169_2560_1_328 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1116 i) ec11169_2560_1_98 ec11169_2560_1_218 (nat_lit 450359894016524288) (ec11169_2560_1_1310 i)) (ec11169_2560_1_1121 i ec11169_2560_1_1 (ec11169_2560_1_960 i) ec11169_2560_1_343 (ec11169_2560_1_1262 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1801439576070553604) ec11169_2560_1_114 (ec11169_2560_1_1110 i) (Nat.add ec11169_2560_1_584 ec11169_2560_1_661) ec11169_2560_1_169 (ec11169_2560_1_960 i) (Nat.mul (nat_lit 450359894016524288) ec11169_2560_1_253) (ec11169_2560_1_172 ec11169_2560_1_35) (ec11169_2560_1_1152 i (nat_lit 450359894016524288) (ec11169_2560_1_1322 i)) (ec11169_2560_1_1130 i ec11169_2560_1_35 (ec11169_2560_1_960 i) ec11169_2560_1_315 (ec11169_2560_1_1274 i)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1132 i) ec11169_2560_1_584 ec11169_2560_1_661 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1132 i) ec11169_2560_1_557 Bool.true (nat_lit 65535) (ec11169_2560_1_1138 i ec11169_2560_1_194 (ec11169_2560_1_977 i) ec11169_2560_1_330 ec11169_2560_1_398 (ec11169_2560_1_1136 i ec11169_2560_1_98 ec11169_2560_1_245 (nat_lit 6871946625024) (ec11169_2560_1_1130 i (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1801439576070553604)) (ec11169_2560_1_1304 i))) (ec11169_2560_1_1131 i ec11169_2560_1_72 (ec11169_2560_1_977 i) (ec11169_2560_1_993 i) (ec11169_2560_1_1134 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 27487790956548) ec11169_2560_1_138 (ec11169_2560_1_1142 i) (Nat.add ec11169_2560_1_582 ec11169_2560_1_658) ec11169_2560_1_194 (ec11169_2560_1_977 i) (Nat.mul (nat_lit 6871946625024) ec11169_2560_1_202) (ec11169_2560_1_161 ec11169_2560_1_28) (ec11169_2560_1_1196 i (nat_lit 6871946625024) (ec11169_2560_1_1333 i)) (ec11169_2560_1_1170 i ec11169_2560_1_28 (ec11169_2560_1_977 i) ec11169_2560_1_277 (ec11169_2560_1_1291 i)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1162 i) ec11169_2560_1_582 ec11169_2560_1_658 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1162 i) ec11169_2560_1_560 Bool.true (nat_lit 65535) (ec11169_2560_1_1177 i ec11169_2560_1_180 (ec11169_2560_1_998 i) ec11169_2560_1_337 ec11169_2560_1_369 (ec11169_2560_1_1183 i ec11169_2560_1_98 ec11169_2560_1_236 (nat_lit 104857600) (ec11169_2560_1_1170 i (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27487790956548)) (ec11169_2560_1_1317 i))) (ec11169_2560_1_1173 i ec11169_2560_1_78 (ec11169_2560_1_998 i) (ec11169_2560_1_1017 i) (ec11169_2560_1_1165 i)) (ec11169_2560_1_1298 c C i genericMarker))) (ec11169_2560_1_1177 i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec11169_2560_1_998 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2560_1_977 i) ec11169_2560_1_196) ec11169_2560_1_447 ec11169_2560_1_542 (ec11169_2560_1_1183 i (ec11169_2560_1_998 i) ec11169_2560_1_391 (nat_lit 65536) (ec11169_2560_1_1170 i ec11169_2560_1_78 (ec11169_2560_1_998 i) (ec11169_2560_1_1017 i) (ec11169_2560_1_1165 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2560_1_1162 i) (ec11169_2560_1_977 i) ec11169_2560_1_196 ec11169_2560_1_291 ec11169_2560_1_340 (ec11169_2560_1_1173 i ec11169_2560_1_28 (ec11169_2560_1_977 i) ec11169_2560_1_277 (ec11169_2560_1_1291 i)) (ec11169_2560_1_1196 i (nat_lit 1048576) (ec11169_2560_1_1333 i))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec11169_2560_1_977 i)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_977 i) (ec11169_2560_1_1281 c C i genericMarker)))))))) (ec11169_2560_1_1138 i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec11169_2560_1_977 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2560_1_960 i) ec11169_2560_1_196) ec11169_2560_1_433 ec11169_2560_1_548 (ec11169_2560_1_1136 i (ec11169_2560_1_977 i) ec11169_2560_1_420 (nat_lit 65536) (ec11169_2560_1_1130 i ec11169_2560_1_72 (ec11169_2560_1_977 i) (ec11169_2560_1_993 i) (ec11169_2560_1_1134 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2560_1_1132 i) (ec11169_2560_1_960 i) ec11169_2560_1_196 ec11169_2560_1_318 ec11169_2560_1_314 (ec11169_2560_1_1131 i ec11169_2560_1_35 (ec11169_2560_1_960 i) ec11169_2560_1_315 (ec11169_2560_1_1274 i)) (ec11169_2560_1_1152 i (nat_lit 1048576) (ec11169_2560_1_1322 i))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec11169_2560_1_960 i)).2.1 (ec11169_2560_1_1264 c C i genericMarker)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2560_1_1116 i) (ec11169_2560_1_974 i) (ec11169_2560_1_961 i) ec11169_2560_1_520 ec11169_2560_1_405 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_2560_1_1116 i) ec11169_2560_1_98 (ec11169_2560_1_960 i) ec11169_2560_1_218 ec11169_2560_1_295 (ec11169_2560_1_1310 i) (ec11169_2560_1_1115 i ec11169_2560_1_1 (ec11169_2560_1_960 i) ec11169_2560_1_343 (ec11169_2560_1_1262 i))) (ec11169_2560_1_1121 i ec11169_2560_1_86 (ec11169_2560_1_961 i) (ec11169_2560_1_994 i) (ec11169_2560_1_1111 i)) (ec11169_2560_1_968 i))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1035 i) ec11169_2560_1_220 Bool.true (nat_lit 162129517864812544) (ec11169_2560_1_1046 i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_98 (nat_lit 0) ec11169_2560_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2560_1_1035 i)) (ec11169_2560_1_1255 i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))

private theorem ec11169_2560_1_1431 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2560_1_529) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_629 ec11169_2560_1_19) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1360 c C i R ec11169_2560_1_19 ec11169_2560_1_529 ec11169_2560_1_354 (ec11169_2560_1_1428 c C i R)

private theorem ec11169_2560_1_1432 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) ec11169_2560_1_19 ec11169_2560_1_354 :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1359 c C i R ec11169_2560_1_19 ec11169_2560_1_529 ec11169_2560_1_354 (ec11169_2560_1_1428 c C i R)

private theorem ec11169_2560_1_1433 :
    ∀ (c : Real) (C : Nat) (i R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) ec11169_2560_1_10 ec11169_2560_1_336 :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1343 c C i R ec11169_2560_1_10 ec11169_2560_1_193 ec11169_2560_1_336 (ec11169_2560_1_1429 c C i R)

private theorem ec11169_2560_1_1434 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec11169_2560_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec11169_2560_1_959 R)) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_53 (nat_lit 64) (nat_lit 0) ec11169_2560_1_98 (ec11169_2560_1_959 R) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1475739525896764129284) ec11169_2560_1_54 (ec11169_2560_1_1000 R) (Nat.add ec11169_2560_1_504 ec11169_2560_1_361) ec11169_2560_1_176 (ec11169_2560_1_959 R) (Nat.mul (nat_lit 18446744073709551616) ec11169_2560_1_109) (ec11169_2560_1_97 ec11169_2560_1_47) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_1034 R) ec11169_2560_1_98 ec11169_2560_1_109 (nat_lit 18446744073709551616) (ec11169_2560_1_1254 R)) (ec11169_2560_1_1037 R ec11169_2560_1_47 (ec11169_2560_1_959 R) ec11169_2560_1_356 (ec11169_2560_1_1040 R)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1034 R) ec11169_2560_1_504 ec11169_2560_1_361 Bool.true Bool.true (ec11169_2560_1_1047 R ec11169_2560_1_187 (ec11169_2560_1_959 R) ec11169_2560_1_205 ec11169_2560_1_201 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1034 R) ec11169_2560_1_98 ec11169_2560_1_140 (nat_lit 368934881474191032320) (ec11169_2560_1_1037 R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129284)) (ec11169_2560_1_1199 R))) (ec11169_2560_1_1038 R ec11169_2560_1_47 (ec11169_2560_1_959 R) ec11169_2560_1_356 (ec11169_2560_1_1040 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec11169_2560_1_187 (ec11169_2560_1_997 i) (ec11169_2560_1_959 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1475739525896764129364) ec11169_2560_1_142 (ec11169_2560_1_1137 i) (Nat.add ec11169_2560_1_587 ec11169_2560_1_576) ec11169_2560_1_187 (ec11169_2560_1_997 i) (Nat.mul (nat_lit 368934881474191032320) ec11169_2560_1_256) (ec11169_2560_1_165 ec11169_2560_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_1155 i) ec11169_2560_1_98 ec11169_2560_1_256 (nat_lit 368934881474191032320) (ec11169_2560_1_1161 i (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129364)) (ec11169_2560_1_1318 i))) (ec11169_2560_1_1172 i ec11169_2560_1_22 (ec11169_2560_1_997 i) ec11169_2560_1_324 (ec11169_2560_1_1287 i)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1155 i) ec11169_2560_1_587 ec11169_2560_1_576 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1155 i) ec11169_2560_1_559 Bool.true (nat_lit 19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1155 i) ec11169_2560_1_176 (ec11169_2560_1_972 i) ec11169_2560_1_279 ec11169_2560_1_376 (ec11169_2560_1_1178 i ec11169_2560_1_98 ec11169_2560_1_225 (nat_lit 18446744073709551616) (ec11169_2560_1_1172 i (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129364)) (ec11169_2560_1_1318 i))) (ec11169_2560_1_1161 i ec11169_2560_1_60 (ec11169_2560_1_972 i) (ec11169_2560_1_1044 i) (ec11169_2560_1_1168 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec11169_2560_1_176 (ec11169_2560_1_977 i) (ec11169_2560_1_972 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec11169_2560_1_977 i) ec11169_2560_1_176 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec11169_2560_1_977 i) ec11169_2560_1_176) (ec11169_2560_1_998 i) ec11169_2560_1_612 (ec11169_2560_1_99 (ec11169_2560_1_977 i) ec11169_2560_1_98 (ec11169_2560_1_1281 c C i genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194306640) ec11169_2560_1_214 (ec11169_2560_1_1045 i) (Nat.add ec11169_2560_1_733 ec11169_2560_1_729) ec11169_2560_1_612 (ec11169_2560_1_998 i) (Nat.add ec11169_2560_1_419 ec11169_2560_1_484) (ec11169_2560_1_260 ec11169_2560_1_121) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2560_1_1102 i) ec11169_2560_1_184 ec11169_2560_1_535 ec11169_2560_1_419 ec11169_2560_1_484 (ec11169_2560_1_1092 i ec11169_2560_1_20 ec11169_2560_1_184 ec11169_2560_1_351 (ec11169_2560_1_1284 i)) (ec11169_2560_1_1106 i ec11169_2560_1_529 ec11169_2560_1_464 (nat_lit 64) (ec11169_2560_1_1092 i ec11169_2560_1_62 ec11169_2560_1_529 ec11169_2560_1_554 (ec11169_2560_1_1246 i)))) (ec11169_2560_1_1100 i ec11169_2560_1_121 (ec11169_2560_1_998 i) ec11169_2560_1_732 (ec11169_2560_1_1099 i)) (nat_lit 9) ((by decide +kernel)) (ec11169_2560_1_1107 i ec11169_2560_1_733 ec11169_2560_1_729 Bool.true Bool.true (ec11169_2560_1_1107 i ec11169_2560_1_501 ec11169_2560_1_622 Bool.false Bool.true (ec11169_2560_1_1108 i ec11169_2560_1_456 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2560_1_1102 i) ec11169_2560_1_184 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_408 (nat_lit 0) (ec11169_2560_1_1100 i ec11169_2560_1_20 ec11169_2560_1_184 ec11169_2560_1_351 (ec11169_2560_1_1284 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_2560_1_1102 i)) ec11169_2560_1_364)) (ec11169_2560_1_1108 i ec11169_2560_1_603 Bool.true (nat_lit 63) (ec11169_2560_1_1105 i ec11169_2560_1_538 ec11169_2560_1_197 ec11169_2560_1_490 ec11169_2560_1_426 (ec11169_2560_1_1109 i ec11169_2560_1_529 ec11169_2560_1_455 (nat_lit 10) (ec11169_2560_1_1100 i ec11169_2560_1_62 ec11169_2560_1_529 ec11169_2560_1_554 (ec11169_2560_1_1246 i))) (ec11169_2560_1_1106 i ec11169_2560_1_98 ec11169_2560_1_338 (nat_lit 7) (ec11169_2560_1_1315 i)) ec11169_2560_1_951))) (ec11169_2560_1_1107 i ec11169_2560_1_619 ec11169_2560_1_469 Bool.true Bool.true (ec11169_2560_1_1108 i ec11169_2560_1_604 Bool.true (nat_lit 9) (ec11169_2560_1_1105 i ec11169_2560_1_180 (ec11169_2560_1_998 i) ec11169_2560_1_379 ec11169_2560_1_477 (ec11169_2560_1_1109 i ec11169_2560_1_98 ec11169_2560_1_317 (nat_lit 104857600) (ec11169_2560_1_1100 i (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194306640)) (ec11169_2560_1_1302 i))) (ec11169_2560_1_1092 i ec11169_2560_1_121 (ec11169_2560_1_998 i) ec11169_2560_1_732 (ec11169_2560_1_1099 i)) (ec11169_2560_1_1298 c C i genericMarker))) (ec11169_2560_1_1108 i ec11169_2560_1_380 Bool.true (nat_lit 1048575551) (ec11169_2560_1_1105 i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_98 (nat_lit 0) ec11169_2560_1_338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2560_1_1102 i)) (ec11169_2560_1_1315 i) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))) (ec11169_2560_1_1395 c C i genericMarker)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2560_1_1155 i) (ec11169_2560_1_999 i) (ec11169_2560_1_997 i) ec11169_2560_1_450 ec11169_2560_1_357 (ec11169_2560_1_1178 i (ec11169_2560_1_972 i) ec11169_2560_1_418 (nat_lit 20) (ec11169_2560_1_1172 i ec11169_2560_1_60 (ec11169_2560_1_972 i) (ec11169_2560_1_1044 i) (ec11169_2560_1_1168 i))) (ec11169_2560_1_1161 i ec11169_2560_1_22 (ec11169_2560_1_997 i) ec11169_2560_1_324 (ec11169_2560_1_1287 i)) (ec11169_2560_1_1041 i)))) (ec11169_2560_1_1399 c C i genericMarker R a))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1034 R) ec11169_2560_1_250 Bool.true (nat_lit 350488137400481480703) (ec11169_2560_1_1047 R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_98 (nat_lit 0) ec11169_2560_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2560_1_1034 R)) (ec11169_2560_1_1254 R) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec11169_2560_1_1435 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R)) ec11169_2560_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_629 (nat_lit 1)) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1362 c C i R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38029518006839503357579552279758000)) (ec11169_2560_1_1432 c C i R)

private theorem ec11169_2560_1_1436 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2560_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_638 (nat_lit 1)) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1345 c C i R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8430551315724)) (ec11169_2560_1_1433 c C i R)

private theorem ec11169_2560_1_1437 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec11169_2560_1_51 C) (ec11169_2560_1_969 R)) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec11169_2560_1_51 C) (ec11169_2560_1_969 R)).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules C).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_976 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 264) ec11169_2560_1_118 (ec11169_2560_1_1016 R) (Nat.add ec11169_2560_1_287 ec11169_2560_1_738) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_976 R) (nat_lit 0) (ec11169_2560_1_168 ec11169_2560_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_2560_1_1050 R)) (ec11169_2560_1_1063 R ec11169_2560_1_57 (ec11169_2560_1_976 R) ec11169_2560_1_663 (ec11169_2560_1_1048 R)) (nat_lit 0) ((by decide +kernel)) (ec11169_2560_1_1068 R ec11169_2560_1_287 ec11169_2560_1_738 Bool.false Bool.true (ec11169_2560_1_1093 R ec11169_2560_1_184 (nat_lit 0) ec11169_2560_1_226 (ec11169_2560_1_1087 R) (ec11169_2560_1_1060 R (nat_lit 1) ec11169_2560_1_184 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264)) (ec11169_2560_1_1266 R)) ec11169_2560_1_362) (ec11169_2560_1_1068 R ec11169_2560_1_466 ec11169_2560_1_637 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1050 R) ec11169_2560_1_414 Bool.false (nat_lit 63) (ec11169_2560_1_1093 R ec11169_2560_1_529 (nat_lit 0) ec11169_2560_1_288 (ec11169_2560_1_1087 R) (ec11169_2560_1_1060 R ec11169_2560_1_41 ec11169_2560_1_529 ec11169_2560_1_400 (ec11169_2560_1_1224 R)) ec11169_2560_1_954)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1050 R) ec11169_2560_1_612 (ec11169_2560_1_976 R) ec11169_2560_1_537 ec11169_2560_1_402 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_2560_1_1050 R) ec11169_2560_1_184 ec11169_2560_1_535 ec11169_2560_1_199 ec11169_2560_1_415 (ec11169_2560_1_1063 R (nat_lit 1) ec11169_2560_1_184 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264)) (ec11169_2560_1_1266 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1050 R) ec11169_2560_1_529 ec11169_2560_1_297 (nat_lit 64) (ec11169_2560_1_1063 R ec11169_2560_1_41 ec11169_2560_1_529 ec11169_2560_1_400 (ec11169_2560_1_1224 R)))) (ec11169_2560_1_1060 R ec11169_2560_1_57 (ec11169_2560_1_976 R) ec11169_2560_1_663 (ec11169_2560_1_1048 R)) (ec11169_2560_1_1434 c C i genericMarker R a))))))

private theorem ec11169_2560_1_1438 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_959 R) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_997 i) (ec11169_2560_1_959 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 84) ec11169_2560_1_61 (ec11169_2560_1_1145 i) (Nat.add ec11169_2560_1_429 ec11169_2560_1_517) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_997 i) (nat_lit 0) (ec11169_2560_1_108 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_2560_1_1184 i)) (ec11169_2560_1_1182 i (nat_lit 1) (ec11169_2560_1_997 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec11169_2560_1_1296 i)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1184 i) ec11169_2560_1_429 ec11169_2560_1_517 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1184 i) ec11169_2560_1_292 Bool.true (nat_lit 19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1184 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_972 i) (nat_lit 0) ec11169_2560_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2560_1_1184 i)) (ec11169_2560_1_1175 i ec11169_2560_1_23 (ec11169_2560_1_972 i) (ec11169_2560_1_1058 i) (ec11169_2560_1_1180 i)) (ec11169_2560_1_1430 c C i genericMarker))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2560_1_1184 i) (ec11169_2560_1_999 i) (ec11169_2560_1_997 i) ec11169_2560_1_349 ec11169_2560_1_132 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1184 i) (ec11169_2560_1_972 i) ec11169_2560_1_246 (nat_lit 20) (ec11169_2560_1_1182 i ec11169_2560_1_23 (ec11169_2560_1_972 i) (ec11169_2560_1_1058 i) (ec11169_2560_1_1180 i))) (ec11169_2560_1_1175 i (nat_lit 1) (ec11169_2560_1_997 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec11169_2560_1_1296 i)) (ec11169_2560_1_1041 i)))) (ec11169_2560_1_1399 c C i genericMarker R a)

private theorem ec11169_2560_1_1439 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.log R) (ec11169_2560_1_556 C)) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ (ec11169_2560_1_987 C R).1 (ec11169_2560_1_1438 c C i genericMarker R a)

private theorem ec11169_2560_1_1440 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.log R) (ec11169_2560_1_556 C)) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ (ec11169_2560_1_978 C R).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_959 R) (ec11169_2560_1_1438 c C i genericMarker R a))

private theorem ec11169_2560_1_1441 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2560_1_973 C R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2560_1_973 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec11169_2560_1_973 C R)).2.1 (ec11169_2560_1_1440 c C i genericMarker R a)

private theorem ec11169_2560_1_1442 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 4) (ec11169_2560_1_972 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec11169_2560_1_959 R)) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_52 (nat_lit 4) (nat_lit 0) (ec11169_2560_1_972 i) (ec11169_2560_1_959 R) (ec11169_2560_1_1430 c C i genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16777336) ec11169_2560_1_409 (ec11169_2560_1_1265 c C i R) (Nat.add ec11169_2560_1_868 ec11169_2560_1_880) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec11169_2560_1_972 i)) (ec11169_2560_1_959 R) (Nat.mul (nat_lit 16) ec11169_2560_1_565) (ec11169_2560_1_430 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_1270 c C i R) (ec11169_2560_1_972 i) ec11169_2560_1_565 (nat_lit 16) (ec11169_2560_1_1373 c C i R)) (ec11169_2560_1_1272 c C i R (nat_lit 1) (ec11169_2560_1_959 R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16777336)) (ec11169_2560_1_1393 c C i R)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec11169_2560_1_1275 c C i R ec11169_2560_1_868 ec11169_2560_1_880 Bool.true Bool.false (ec11169_2560_1_1275 c C i R ec11169_2560_1_687 ec11169_2560_1_793 Bool.true Bool.false (ec11169_2560_1_1277 c C i R ec11169_2560_1_669 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1270 c C i R) (ec11169_2560_1_965 c C) (ec11169_2560_1_977 i) ec11169_2560_1_511 ec11169_2560_1_526 (ec11169_2560_1_1272 c C i R ec11169_2560_1_64 (ec11169_2560_1_965 c C) (ec11169_2560_1_1086 C R) (ec11169_2560_1_1389 c C i R)) (ec11169_2560_1_1269 c C i R ec11169_2560_1_111 (ec11169_2560_1_977 i) (ec11169_2560_1_1139 c C R) (ec11169_2560_1_1387 c C i R)) (ec11169_2560_1_1256 c C i genericMarker))) (ec11169_2560_1_1275 c C i R ec11169_2560_1_724 ec11169_2560_1_531 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2560_1_1270 c C i R) (ec11169_2560_1_999 i) (ec11169_2560_1_997 i) ec11169_2560_1_579 ec11169_2560_1_547 (ec11169_2560_1_1278 c C i R (ec11169_2560_1_972 i) ec11169_2560_1_563 (nat_lit 20) (ec11169_2560_1_1272 c C i R ec11169_2560_1_325 (ec11169_2560_1_972 i) (ec11169_2560_1_1241 c C i R) (ec11169_2560_1_1271 c C i R))) (ec11169_2560_1_1269 c C i R ec11169_2560_1_223 (ec11169_2560_1_997 i) (ec11169_2560_1_1209 c C i R) (ec11169_2560_1_1374 c C i R)) (ec11169_2560_1_1041 i)) (ec11169_2560_1_1277 c C i R ec11169_2560_1_516 Bool.false (nat_lit 4194303) (ec11169_2560_1_1276 c C i R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_586 C) (nat_lit 0) ec11169_2560_1_492 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2560_1_1270 c C i R)) (ec11169_2560_1_1269 c C i R ec11169_2560_1_12 (ec11169_2560_1_586 C) (ec11169_2560_1_1014 R) (ec11169_2560_1_1390 c C i R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec11169_2560_1_556 C)).1)))) (ec11169_2560_1_1275 c C i R ec11169_2560_1_674 ec11169_2560_1_825 Bool.false Bool.false (ec11169_2560_1_1277 c C i R ec11169_2560_1_652 Bool.false (nat_lit 3) (ec11169_2560_1_1276 c C i R (ec11169_2560_1_598 C) (ec11169_2560_1_965 c C) ec11169_2560_1_515 ec11169_2560_1_513 (ec11169_2560_1_1278 c C i R (ec11169_2560_1_586 C) ec11169_2560_1_487 (nat_lit 1048576) (ec11169_2560_1_1272 c C i R ec11169_2560_1_12 (ec11169_2560_1_586 C) (ec11169_2560_1_1014 R) (ec11169_2560_1_1390 c C i R))) (ec11169_2560_1_1269 c C i R ec11169_2560_1_64 (ec11169_2560_1_965 c C) (ec11169_2560_1_1086 C R) (ec11169_2560_1_1389 c C i R)) (ec11169_2560_1_963 c C))) (ec11169_2560_1_1275 c C i R ec11169_2560_1_659 ec11169_2560_1_722 Bool.false Bool.false (ec11169_2560_1_1276 c C i R (ec11169_2560_1_997 i) (ec11169_2560_1_959 R) ec11169_2560_1_536 ec11169_2560_1_431 (ec11169_2560_1_1272 c C i R ec11169_2560_1_223 (ec11169_2560_1_997 i) (ec11169_2560_1_1209 c C i R) (ec11169_2560_1_1374 c C i R)) (ec11169_2560_1_1269 c C i R (nat_lit 1) (ec11169_2560_1_959 R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16777336)) (ec11169_2560_1_1393 c C i R)) (ec11169_2560_1_1399 c C i genericMarker R a)) (ec11169_2560_1_1277 c C i R ec11169_2560_1_710 Bool.false (nat_lit 3) (ec11169_2560_1_1276 c C i R (ec11169_2560_1_977 i) (ec11169_2560_1_972 i) ec11169_2560_1_530 ec11169_2560_1_565 (ec11169_2560_1_1272 c C i R ec11169_2560_1_111 (ec11169_2560_1_977 i) (ec11169_2560_1_1139 c C R) (ec11169_2560_1_1387 c C i R)) (ec11169_2560_1_1373 c C i R) (ec11169_2560_1_1395 c C i genericMarker)))))))

private theorem ec11169_2560_1_1443 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add ec11169_2560_1_861 ec11169_2560_1_796) (Bool.or Bool.false Bool.false) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1348 c C i R ec11169_2560_1_861 ec11169_2560_1_796 Bool.false Bool.false (ec11169_2560_1_1347 c C i R ec11169_2560_1_856 Bool.false (nat_lit 4999) (ec11169_2560_1_1349 c C i R (ec11169_2560_1_598 C) (ec11169_2560_1_965 c C) ec11169_2560_1_757 ec11169_2560_1_727 (ec11169_2560_1_1354 c C i R (ec11169_2560_1_586 C) ec11169_2560_1_750 (nat_lit 1048576) (ec11169_2560_1_1345 c C i R ec11169_2560_1_523 (ec11169_2560_1_586 C) (ec11169_2560_1_1303 c C i R) (ec11169_2560_1_1409 c C i R))) (ec11169_2560_1_1342 c C i R ec11169_2560_1_395 (ec11169_2560_1_965 c C) (ec11169_2560_1_1243 C R) (ec11169_2560_1_1417 c C i R)) (ec11169_2560_1_963 c C))) (ec11169_2560_1_1347 c C i R ec11169_2560_1_791 Bool.false (nat_lit 4949) (ec11169_2560_1_1355 c C i R (ec11169_2560_1_980 C R) (nat_lit 0) ec11169_2560_1_779 (ec11169_2560_1_1351 c C i R) (ec11169_2560_1_1397 c C i R) (ec11169_2560_1_1437 c C i genericMarker R a)))

private theorem ec11169_2560_1_1444 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) ec11169_2560_1_941 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add ec11169_2560_1_911 ec11169_2560_1_941) (Bool.or Bool.false Bool.true) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1348 c C i R ec11169_2560_1_911 ec11169_2560_1_941 Bool.false Bool.true (ec11169_2560_1_1443 c C i genericMarker R a)

private theorem ec11169_2560_1_1445 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add ec11169_2560_1_850 ec11169_2560_1_863) (Bool.or Bool.true Bool.false) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) ↦ ec11169_2560_1_1348 c C i R ec11169_2560_1_850 ec11169_2560_1_863 Bool.true Bool.false (ec11169_2560_1_1347 c C i R ec11169_2560_1_846 Bool.true (nat_lit 4999) (ec11169_2560_1_1352 c C i R (ec11169_2560_1_965 c C) (ec11169_2560_1_998 i) ec11169_2560_1_725 ec11169_2560_1_734 (ec11169_2560_1_1345 c C i R ec11169_2560_1_395 (ec11169_2560_1_965 c C) (ec11169_2560_1_1243 C R) (ec11169_2560_1_1417 c C i R)) (ec11169_2560_1_1342 c C i R ec11169_2560_1_436 (ec11169_2560_1_998 i) (ec11169_2560_1_1260 c C R) (ec11169_2560_1_1415 c C i R)) (ec11169_2560_1_1280 c C i genericMarker))) (ec11169_2560_1_1347 c C i R ec11169_2560_1_854 Bool.false (nat_lit 49) (ec11169_2560_1_1350 c C i R (ec11169_2560_1_984 C R) (ec11169_2560_1_989 C R) ec11169_2560_1_744 ec11169_2560_1_740 (ec11169_2560_1_1345 c C i R ec11169_2560_1_508 (ec11169_2560_1_984 C R) (ec11169_2560_1_1292 c C i R) (ec11169_2560_1_1411 c C i R)) (ec11169_2560_1_1342 c C i R ec11169_2560_1_488 (ec11169_2560_1_989 C R) (ec11169_2560_1_1283 c C i R) (ec11169_2560_1_1413 c C i R)) (ec11169_2560_1_1002 C R)))

private theorem ec11169_2560_1_1446 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1232 C R) (Nat.add ec11169_2560_1_532 ec11169_2560_1_815) (Bool.or Bool.false Bool.true) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1237 C R ec11169_2560_1_532 ec11169_2560_1_815 Bool.false Bool.true (ec11169_2560_1_1238 C R ec11169_2560_1_514 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2560_1_1232 C R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_980 C R) (nat_lit 0) ec11169_2560_1_494 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2560_1_1232 C R)) (ec11169_2560_1_1229 C R ec11169_2560_1_145 (ec11169_2560_1_980 C R) (ec11169_2560_1_1166 C R) (ec11169_2560_1_1233 C R)) (ec11169_2560_1_1437 c C i genericMarker R a))) (ec11169_2560_1_1237 C R ec11169_2560_1_610 ec11169_2560_1_719 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1232 C R) ec11169_2560_1_175 (ec11169_2560_1_1015 R) ec11169_2560_1_390 ec11169_2560_1_489 (ec11169_2560_1_1240 C R ec11169_2560_1_98 ec11169_2560_1_296 (nat_lit 1104) (ec11169_2560_1_1231 C R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4716)) (ec11169_2560_1_1384 C R))) (ec11169_2560_1_1239 C R (ec11169_2560_1_992 R) ec11169_2560_1_453 (nat_lit 25) (ec11169_2560_1_1229 C R ec11169_2560_1_59 (ec11169_2560_1_992 R) (ec11169_2560_1_1049 C R) (ec11169_2560_1_1324 C R))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4616) ec11169_2560_1_144 (ec11169_2560_1_1140 R) (Nat.add ec11169_2560_1_575 ec11169_2560_1_585) ec11169_2560_1_175 (ec11169_2560_1_1015 R) (Nat.mul (nat_lit 1104) ec11169_2560_1_255) (Nat.mul (nat_lit 25) ec11169_2560_1_313) (ec11169_2560_1_1179 R ec11169_2560_1_98 ec11169_2560_1_255 (nat_lit 1104) (ec11169_2560_1_1164 R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4616)) (ec11169_2560_1_1320 R))) (ec11169_2560_1_1185 R (ec11169_2560_1_992 R) ec11169_2560_1_313 (nat_lit 25) (ec11169_2560_1_1163 R ec11169_2560_1_7 (ec11169_2560_1_992 R) ec11169_2560_1_274 (ec11169_2560_1_1290 R))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1156 R) ec11169_2560_1_575 ec11169_2560_1_585 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1156 R) ec11169_2560_1_175 (ec11169_2560_1_995 R) ec11169_2560_1_300 ec11169_2560_1_457 (ec11169_2560_1_1185 R ec11169_2560_1_98 ec11169_2560_1_231 (nat_lit 1104) (ec11169_2560_1_1163 R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4616)) (ec11169_2560_1_1320 R))) (ec11169_2560_1_1179 R (ec11169_2560_1_976 R) ec11169_2560_1_421 (nat_lit 25) (ec11169_2560_1_1164 R ec11169_2560_1_89 (ec11169_2560_1_976 R) (ec11169_2560_1_1043 R) (ec11169_2560_1_1154 R))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44064) ec11169_2560_1_217 (ec11169_2560_1_1021 R) (Nat.add ec11169_2560_1_498 ec11169_2560_1_823) ec11169_2560_1_175 (ec11169_2560_1_995 R) (Nat.mul (nat_lit 1104) ec11169_2560_1_332) (Nat.mul (nat_lit 25) ec11169_2560_1_473) (ec11169_2560_1_1083 R ec11169_2560_1_98 ec11169_2560_1_332 (nat_lit 1104) (ec11169_2560_1_1059 R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44064)) (ec11169_2560_1_1289 R))) (ec11169_2560_1_1071 R (ec11169_2560_1_976 R) ec11169_2560_1_473 (nat_lit 25) (ec11169_2560_1_1062 R ec11169_2560_1_113 (ec11169_2560_1_976 R) ec11169_2560_1_730 (ec11169_2560_1_1061 R))) (nat_lit 3) ((by decide +kernel)) (ec11169_2560_1_1072 R ec11169_2560_1_498 ec11169_2560_1_823 Bool.false Bool.true (ec11169_2560_1_1070 R ec11169_2560_1_448 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2560_1_1066 R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_184 (nat_lit 0) ec11169_2560_1_417 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2560_1_1066 R)) (ec11169_2560_1_1059 R ec11169_2560_1_4 ec11169_2560_1_184 ec11169_2560_1_326 (ec11169_2560_1_1268 R)) ec11169_2560_1_362)) (ec11169_2560_1_1072 R ec11169_2560_1_621 ec11169_2560_1_731 Bool.true Bool.true (ec11169_2560_1_1070 R ec11169_2560_1_609 Bool.true (nat_lit 63) (ec11169_2560_1_1090 R ec11169_2560_1_185 ec11169_2560_1_534 ec11169_2560_1_383 ec11169_2560_1_496 (ec11169_2560_1_1071 R ec11169_2560_1_98 ec11169_2560_1_321 (nat_lit 69) (ec11169_2560_1_1062 R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44064)) (ec11169_2560_1_1289 R))) (ec11169_2560_1_1083 R ec11169_2560_1_529 ec11169_2560_1_434 (nat_lit 100) (ec11169_2560_1_1059 R ec11169_2560_1_79 ec11169_2560_1_529 ec11169_2560_1_551 (ec11169_2560_1_1226 R))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec11169_2560_1_1070 R ec11169_2560_1_717 Bool.true (nat_lit 99) (ec11169_2560_1_1090 R ec11169_2560_1_612 (ec11169_2560_1_976 R) ec11169_2560_1_606 ec11169_2560_1_495 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_2560_1_1066 R) ec11169_2560_1_184 ec11169_2560_1_535 ec11169_2560_1_377 ec11169_2560_1_474 (ec11169_2560_1_1062 R ec11169_2560_1_4 ec11169_2560_1_184 ec11169_2560_1_326 (ec11169_2560_1_1268 R)) (ec11169_2560_1_1071 R ec11169_2560_1_529 ec11169_2560_1_454 (nat_lit 64) (ec11169_2560_1_1062 R ec11169_2560_1_79 ec11169_2560_1_529 ec11169_2560_1_551 (ec11169_2560_1_1226 R)))) (ec11169_2560_1_1059 R ec11169_2560_1_113 (ec11169_2560_1_976 R) ec11169_2560_1_730 (ec11169_2560_1_1061 R)) (ec11169_2560_1_1434 c C i genericMarker R a))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1156 R) ec11169_2560_1_567 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2560_1_1156 R) (ec11169_2560_1_976 R) (ec11169_2560_1_992 R) ec11169_2560_1_382 ec11169_2560_1_281 (ec11169_2560_1_1163 R ec11169_2560_1_89 (ec11169_2560_1_976 R) (ec11169_2560_1_1043 R) (ec11169_2560_1_1154 R)) (ec11169_2560_1_1164 R ec11169_2560_1_7 (ec11169_2560_1_992 R) ec11169_2560_1_274 (ec11169_2560_1_1290 R)) (ec11169_2560_1_1321 R)))))) (ec11169_2560_1_1238 C R ec11169_2560_1_699 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2560_1_1232 C R) (ec11169_2560_1_1104 C R) (ec11169_2560_1_1006 C R) ec11169_2560_1_613 ec11169_2560_1_372 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec11169_2560_1_1232 C R) (ec11169_2560_1_980 C R) (ec11169_2560_1_992 R) ec11169_2560_1_472 ec11169_2560_1_460 (ec11169_2560_1_1231 C R ec11169_2560_1_145 (ec11169_2560_1_980 C R) (ec11169_2560_1_1166 C R) (ec11169_2560_1_1233 C R)) (ec11169_2560_1_1231 C R ec11169_2560_1_59 (ec11169_2560_1_992 R) (ec11169_2560_1_1049 C R) (ec11169_2560_1_1324 C R))) (ec11169_2560_1_1229 C R ec11169_2560_1_48 (ec11169_2560_1_1006 C R) ec11169_2560_1_335 (ec11169_2560_1_1377 C R)) (ec11169_2560_1_1383 C R))))

private theorem ec11169_2560_1_1447 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → @LT.lt Real Real.instLT ec11169_2560_1_175 (ec11169_2560_1_1029 C R) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4716) ec11169_2560_1_249 (ec11169_2560_1_1227 C R) (Nat.add ec11169_2560_1_532 ec11169_2560_1_815) ec11169_2560_1_175 (ec11169_2560_1_1029 C R) (Nat.mul (nat_lit 1104) ec11169_2560_1_327) (Nat.mul (nat_lit 25) ec11169_2560_1_425) (ec11169_2560_1_1239 C R ec11169_2560_1_98 ec11169_2560_1_327 (nat_lit 1104) (ec11169_2560_1_1229 C R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4716)) (ec11169_2560_1_1384 C R))) (ec11169_2560_1_1240 C R (ec11169_2560_1_1006 C R) ec11169_2560_1_425 (nat_lit 25) (ec11169_2560_1_1231 C R ec11169_2560_1_48 (ec11169_2560_1_1006 C R) ec11169_2560_1_335 (ec11169_2560_1_1377 C R))) (nat_lit 0) ((by decide +kernel)) (ec11169_2560_1_1446 c C i genericMarker R a)

private theorem ec11169_2560_1_1448 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add ec11169_2560_1_828 ec11169_2560_1_681) (Bool.or Bool.true Bool.true) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1348 c C i R ec11169_2560_1_828 ec11169_2560_1_681 Bool.true Bool.true (ec11169_2560_1_1347 c C i R ec11169_2560_1_824 Bool.true (nat_lit 198) (ec11169_2560_1_1352 c C i R ec11169_2560_1_185 ec11169_2560_1_534 ec11169_2560_1_673 ec11169_2560_1_704 (ec11169_2560_1_1354 c C i R ec11169_2560_1_98 ec11169_2560_1_651 (nat_lit 69) (ec11169_2560_1_1436 c C i R)) (ec11169_2560_1_1356 c C i R (nat_lit 100) (ec11169_2560_1_1426 c C i R)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec11169_2560_1_1347 c C i R ec11169_2560_1_670 Bool.true (nat_lit 524288013730) (ec11169_2560_1_1352 c C i R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_98 (nat_lit 0) ec11169_2560_1_654 (ec11169_2560_1_1351 c C i R) (ec11169_2560_1_1342 c C i R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8430551315724)) (ec11169_2560_1_1433 c C i R)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec11169_2560_1_1449 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) ec11169_2560_1_916 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add ec11169_2560_1_883 ec11169_2560_1_916) (Bool.or Bool.true Bool.true) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1348 c C i R ec11169_2560_1_883 ec11169_2560_1_916 Bool.true Bool.true (ec11169_2560_1_1448 c C i R)

private theorem ec11169_2560_1_1450 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1202 C R) (Nat.add ec11169_2560_1_307 ec11169_2560_1_459) Bool.true :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec11169_2560_1_1202 C R) ec11169_2560_1_175 (ec11169_2560_1_1029 C R) ec11169_2560_1_307 ec11169_2560_1_459 (ec11169_2560_1_1208 C R ec11169_2560_1_98 ec11169_2560_1_239 (nat_lit 1104) (ec11169_2560_1_1203 C R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 451700)) (ec11169_2560_1_1331 C R))) (ec11169_2560_1_1212 C R (ec11169_2560_1_1006 C R) ec11169_2560_1_394 (nat_lit 25) (ec11169_2560_1_1204 C R ec11169_2560_1_92 (ec11169_2560_1_1006 C R) (ec11169_2560_1_1056 C R) (ec11169_2560_1_1206 C R))) (ec11169_2560_1_1447 c C i genericMarker R a)

private theorem ec11169_2560_1_1451 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1202 C R) (Nat.mul (Nat.succ (nat_lit 99)) ec11169_2560_1_580) Bool.true :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1210 C R ec11169_2560_1_580 Bool.true (nat_lit 99) (ec11169_2560_1_1450 c C i genericMarker R a)

private theorem ec11169_2560_1_1452 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add ec11169_2560_1_817 ec11169_2560_1_675) (Bool.or Bool.true Bool.true) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1365 c C i R ec11169_2560_1_817 ec11169_2560_1_675 Bool.true Bool.true (ec11169_2560_1_1372 c C i R ec11169_2560_1_812 Bool.true (nat_lit 1717960704000) (ec11169_2560_1_1371 c C i R ec11169_2560_1_534 ec11169_2560_1_163 ec11169_2560_1_667 ec11169_2560_1_657 (ec11169_2560_1_1375 c C i R (nat_lit 100) (ec11169_2560_1_1431 c C i R)) (ec11169_2560_1_1376 c C i R (nat_lit 70) (ec11169_2560_1_1435 c C i R)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec11169_2560_1_1372 c C i R ec11169_2560_1_656 Bool.true (nat_lit 9507379501709875836697645731020729) (ec11169_2560_1_1371 c C i R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_98 (nat_lit 0) ec11169_2560_1_635 (ec11169_2560_1_1363 c C i R) (ec11169_2560_1_1435 c C i R) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec11169_2560_1_1453 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1202 C R) ec11169_2560_1_597 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1202 C R) (Nat.add ec11169_2560_1_596 ec11169_2560_1_597) (Bool.or Bool.true Bool.false) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1202 C R) ec11169_2560_1_596 ec11169_2560_1_597 Bool.true Bool.false (ec11169_2560_1_1451 c C i genericMarker R a)

private theorem ec11169_2560_1_1454 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) ec11169_2560_1_914 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add ec11169_2560_1_877 ec11169_2560_1_914) (Bool.or Bool.true Bool.true) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1365 c C i R ec11169_2560_1_877 ec11169_2560_1_914 Bool.true Bool.true (ec11169_2560_1_1452 c C i R)

private theorem ec11169_2560_1_1455 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1202 C R) (Nat.add ec11169_2560_1_596 ec11169_2560_1_597) (Bool.or Bool.true Bool.false) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1453 c C i genericMarker R a (ec11169_2560_1_1210 C R ec11169_2560_1_577 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec11169_2560_1_1202 C R) (ec11169_2560_1_1033 C R) (ec11169_2560_1_1003 C R) ec11169_2560_1_439 ec11169_2560_1_316 (ec11169_2560_1_1208 C R (ec11169_2560_1_1006 C R) ec11169_2560_1_388 (nat_lit 100) (ec11169_2560_1_1203 C R ec11169_2560_1_92 (ec11169_2560_1_1006 C R) (ec11169_2560_1_1056 C R) (ec11169_2560_1_1206 C R))) (ec11169_2560_1_1204 C R ec11169_2560_1_11 (ec11169_2560_1_1003 C R) ec11169_2560_1_329 (ec11169_2560_1_1305 C R)) (ec11169_2560_1_1297 C R)))

private theorem ec11169_2560_1_1456 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add ec11169_2560_1_901 ec11169_2560_1_858) (Bool.or Bool.false Bool.false) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1348 c C i R ec11169_2560_1_901 ec11169_2560_1_858 Bool.false Bool.false (ec11169_2560_1_1347 c C i R ec11169_2560_1_899 Bool.false (nat_lit 4999) (ec11169_2560_1_1350 c C i R (ec11169_2560_1_1104 C R) (ec11169_2560_1_1006 C R) ec11169_2560_1_870 ec11169_2560_1_707 (ec11169_2560_1_1353 c C i R (ec11169_2560_1_980 C R) (ec11169_2560_1_992 R) ec11169_2560_1_786 ec11169_2560_1_718 (ec11169_2560_1_1345 c C i R ec11169_2560_1_618 (ec11169_2560_1_980 C R) (ec11169_2560_1_1332 c C i R) (ec11169_2560_1_1391 c C i R)) (ec11169_2560_1_1345 c C i R ec11169_2560_1_283 (ec11169_2560_1_992 R) (ec11169_2560_1_1207 C R) (ec11169_2560_1_1419 c C i R))) (ec11169_2560_1_1342 c C i R ec11169_2560_1_257 (ec11169_2560_1_1006 C R) (ec11169_2560_1_1122 C R) (ec11169_2560_1_1422 c C i R)) (ec11169_2560_1_1383 C R))) (ec11169_2560_1_1347 c C i R ec11169_2560_1_853 Bool.false (nat_lit 4999) (ec11169_2560_1_1350 c C i R (ec11169_2560_1_976 R) (ec11169_2560_1_992 R) ec11169_2560_1_755 ec11169_2560_1_713 (ec11169_2560_1_1345 c C i R ec11169_2560_1_550 (ec11169_2560_1_976 R) (ec11169_2560_1_1306 c C i R) (ec11169_2560_1_1406 c C i R)) (ec11169_2560_1_1342 c C i R ec11169_2560_1_283 (ec11169_2560_1_992 R) (ec11169_2560_1_1207 C R) (ec11169_2560_1_1419 c C i R)) (ec11169_2560_1_1321 R)))

private theorem ec11169_2560_1_1457 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → @LT.lt Real Real.instLT ec11169_2560_1_158 (ec11169_2560_1_1003 C R) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 451700) ec11169_2560_1_131 (ec11169_2560_1_1176 C R) (Nat.add ec11169_2560_1_596 ec11169_2560_1_597) ec11169_2560_1_158 (ec11169_2560_1_1003 C R) (Nat.mul (nat_lit 4416) ec11169_2560_1_254) (ec11169_2560_1_190 ec11169_2560_1_11) (ec11169_2560_1_1212 C R ec11169_2560_1_98 ec11169_2560_1_254 (nat_lit 4416) (ec11169_2560_1_1204 C R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 451700)) (ec11169_2560_1_1331 C R))) (ec11169_2560_1_1203 C R ec11169_2560_1_11 (ec11169_2560_1_1003 C R) ec11169_2560_1_329 (ec11169_2560_1_1305 C R)) (nat_lit 24) ((by decide +kernel)) (ec11169_2560_1_1455 c C i genericMarker R a)

private theorem ec11169_2560_1_1458 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → @LE.le Real Real.instLE (ec11169_2560_1_1003 C R) (ec11169_2560_1_984 C R) → @LT.lt Real Real.instLT ec11169_2560_1_158 (ec11169_2560_1_984 C R) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_232 (ec11169_2560_1_1003 C R) (ec11169_2560_1_984 C R) (ec11169_2560_1_1457 c C i genericMarker R a)

private theorem ec11169_2560_1_1459 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add ec11169_2560_1_862 ec11169_2560_1_896) (Bool.or Bool.false Bool.false) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1365 c C i R ec11169_2560_1_862 ec11169_2560_1_896 Bool.false Bool.false (ec11169_2560_1_1372 c C i R ec11169_2560_1_857 Bool.false (nat_lit 6553599) (ec11169_2560_1_1364 c C i R (ec11169_2560_1_984 C R) (ec11169_2560_1_989 C R) ec11169_2560_1_747 ec11169_2560_1_742 (ec11169_2560_1_1360 c C i R ec11169_2560_1_525 (ec11169_2560_1_984 C R) (ec11169_2560_1_1307 c C i R) (ec11169_2560_1_1408 c C i R)) (ec11169_2560_1_1362 c C i R ec11169_2560_1_510 (ec11169_2560_1_989 C R) (ec11169_2560_1_1301 c C i R) (ec11169_2560_1_1410 c C i R)) (ec11169_2560_1_1002 C R))) (ec11169_2560_1_1372 c C i R ec11169_2560_1_895 Bool.false (nat_lit 171798691840099) (ec11169_2560_1_1368 c C i R (ec11169_2560_1_1009 c C R) (ec11169_2560_1_1004 c C R) ec11169_2560_1_716 ec11169_2560_1_834 (ec11169_2560_1_1360 c C i R ec11169_2560_1_410 (ec11169_2560_1_1009 c C R) (ec11169_2560_1_1259 C R) (ec11169_2560_1_1416 c C i R)) (ec11169_2560_1_1367 c C i R (ec11169_2560_1_983 c C R) ec11169_2560_1_529 ec11169_2560_1_752 ec11169_2560_1_653 (ec11169_2560_1_1407 c C i R) (ec11169_2560_1_1362 c C i R ec11169_2560_1_19 ec11169_2560_1_529 ec11169_2560_1_354 (ec11169_2560_1_1428 c C i R))) (ec11169_2560_1_1013 c C R)))

private theorem ec11169_2560_1_1460 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → @LT.lt Real Real.instLT ec11169_2560_1_158 (ec11169_2560_1_984 C R) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1458 c C i genericMarker R a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec11169_2560_1_984 C R) (ec11169_2560_1_1003 C R) (ec11169_2560_1_1382 C R))

private theorem ec11169_2560_1_1461 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → @LE.le Real Real.instLE (ec11169_2560_1_984 C R) (ec11169_2560_1_989 C R) → @LT.lt Real Real.instLT ec11169_2560_1_158 (ec11169_2560_1_989 C R) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_232 (ec11169_2560_1_984 C R) (ec11169_2560_1_989 C R) (ec11169_2560_1_1460 c C i genericMarker R a)

private theorem ec11169_2560_1_1462 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → @LT.lt Real Real.instLT ec11169_2560_1_158 (ec11169_2560_1_989 C R) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1461 c C i genericMarker R a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec11169_2560_1_989 C R) (ec11169_2560_1_984 C R) (ec11169_2560_1_1002 C R))

private theorem ec11169_2560_1_1463 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) ec11169_2560_1_928 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add ec11169_2560_1_924 ec11169_2560_1_928) (Bool.or Bool.false Bool.false) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1365 c C i R ec11169_2560_1_924 ec11169_2560_1_928 Bool.false Bool.false (ec11169_2560_1_1459 c C i R)

private theorem ec11169_2560_1_1464 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → @LE.le Real Real.instLE (ec11169_2560_1_989 C R) (ec11169_2560_1_1026 c C R) → @LT.lt Real Real.instLT ec11169_2560_1_158 (ec11169_2560_1_1026 c C R) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_232 (ec11169_2560_1_989 C R) (ec11169_2560_1_1026 c C R) (ec11169_2560_1_1462 c C i genericMarker R a)

private theorem ec11169_2560_1_1465 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1160 C R) (Nat.add ec11169_2560_1_346 ec11169_2560_1_331) Bool.true :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1186 C R ec11169_2560_1_158 (ec11169_2560_1_989 C R) ec11169_2560_1_346 ec11169_2560_1_331 (ec11169_2560_1_1174 C R ec11169_2560_1_98 ec11169_2560_1_227 (nat_lit 4416) (ec11169_2560_1_1158 C R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1157890052)) (ec11169_2560_1_1319 C R))) (ec11169_2560_1_1171 C R ec11169_2560_1_29 (ec11169_2560_1_989 C R) ec11169_2560_1_285 (ec11169_2560_1_1288 C R)) (ec11169_2560_1_1462 c C i genericMarker R a)

private theorem ec11169_2560_1_1466 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1160 C R) (Nat.mul (Nat.succ (nat_lit 65535)) ec11169_2560_1_541) Bool.true :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1160 C R) ec11169_2560_1_541 Bool.true (nat_lit 65535) (ec11169_2560_1_1465 c C i genericMarker R a)

private theorem ec11169_2560_1_1467 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1160 C R) ec11169_2560_1_655 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1160 C R) (Nat.add ec11169_2560_1_569 ec11169_2560_1_655) (Bool.or Bool.true Bool.true) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1160 C R) ec11169_2560_1_569 ec11169_2560_1_655 Bool.true Bool.true (ec11169_2560_1_1466 c C i genericMarker R a)

private theorem ec11169_2560_1_1468 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add ec11169_2560_1_816 ec11169_2560_1_845) (Bool.or Bool.false Bool.false) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1348 c C i R ec11169_2560_1_816 ec11169_2560_1_845 Bool.false Bool.false (ec11169_2560_1_1347 c C i R ec11169_2560_1_813 Bool.false (nat_lit 524287999999) (ec11169_2560_1_1350 c C i R ec11169_2560_1_98 ec11169_2560_1_193 ec11169_2560_1_651 ec11169_2560_1_665 (ec11169_2560_1_1436 c C i R) (ec11169_2560_1_1342 c C i R ec11169_2560_1_10 ec11169_2560_1_193 ec11169_2560_1_336 (ec11169_2560_1_1429 c C i R)) ec11169_2560_1_555)) (ec11169_2560_1_1347 c C i R ec11169_2560_1_842 Bool.false (nat_lit 49) (ec11169_2560_1_1350 c C i R (ec11169_2560_1_1003 C R) (ec11169_2560_1_984 C R) ec11169_2560_1_676 ec11169_2560_1_746 (ec11169_2560_1_1345 c C i R ec11169_2560_1_68 (ec11169_2560_1_1003 C R) ec11169_2560_1_552 (ec11169_2560_1_1427 c C i R)) (ec11169_2560_1_1342 c C i R ec11169_2560_1_508 (ec11169_2560_1_984 C R) (ec11169_2560_1_1292 c C i R) (ec11169_2560_1_1411 c C i R)) (ec11169_2560_1_1382 C R)))

private theorem ec11169_2560_1_1469 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) ec11169_2560_1_935 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add ec11169_2560_1_909 ec11169_2560_1_935) (Bool.or Bool.false Bool.false) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1348 c C i R ec11169_2560_1_909 ec11169_2560_1_935 Bool.false Bool.false (ec11169_2560_1_1468 c C i R)

private theorem ec11169_2560_1_1470 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add ec11169_2560_1_748 ec11169_2560_1_822) Bool.true :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1371 c C i R (ec11169_2560_1_1018 C R) (ec11169_2560_1_990 C R) ec11169_2560_1_748 ec11169_2560_1_822 (ec11169_2560_1_1366 c C i R (ec11169_2560_1_989 C R) ec11169_2560_1_743 (nat_lit 65536) (ec11169_2560_1_1360 c C i R ec11169_2560_1_510 (ec11169_2560_1_989 C R) (ec11169_2560_1_1301 c C i R) (ec11169_2560_1_1410 c C i R))) (ec11169_2560_1_1367 c C i R (ec11169_2560_1_973 C R) ec11169_2560_1_196 ec11169_2560_1_709 ec11169_2560_1_660 (ec11169_2560_1_1420 c C i R) (ec11169_2560_1_1376 c C i R (nat_lit 1048576) (ec11169_2560_1_1435 c C i R))) (ec11169_2560_1_1441 c C i genericMarker R a)

private theorem ec11169_2560_1_1471 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.mul (Nat.succ (nat_lit 99)) ec11169_2560_1_893) Bool.true :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1372 c C i R ec11169_2560_1_893 Bool.true (nat_lit 99) (ec11169_2560_1_1470 c C i genericMarker R a)

private theorem ec11169_2560_1_1472 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) ec11169_2560_1_794 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add ec11169_2560_1_894 ec11169_2560_1_794) (Bool.or Bool.true Bool.false) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1365 c C i R ec11169_2560_1_894 ec11169_2560_1_794 Bool.true Bool.false (ec11169_2560_1_1471 c C i genericMarker R a)

private theorem ec11169_2560_1_1473 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add ec11169_2560_1_826 ec11169_2560_1_898) (Bool.or Bool.false Bool.false) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1365 c C i R ec11169_2560_1_826 ec11169_2560_1_898 Bool.false Bool.false (ec11169_2560_1_1372 c C i R ec11169_2560_1_821 Bool.false (nat_lit 6553599) (ec11169_2560_1_1364 c C i R (ec11169_2560_1_1033 C R) (ec11169_2560_1_1003 C R) ec11169_2560_1_695 ec11169_2560_1_672 (ec11169_2560_1_1366 c C i R (ec11169_2560_1_1006 C R) ec11169_2560_1_678 (nat_lit 100) (ec11169_2560_1_1360 c C i R ec11169_2560_1_141 (ec11169_2560_1_1006 C R) (ec11169_2560_1_1053 C R) (ec11169_2560_1_1423 c C i R))) (ec11169_2560_1_1362 c C i R ec11169_2560_1_65 (ec11169_2560_1_1003 C R) ec11169_2560_1_643 (ec11169_2560_1_1425 c C i R)) (ec11169_2560_1_1297 C R))) (ec11169_2560_1_1372 c C i R ec11169_2560_1_897 Bool.false (nat_lit 655359999) (ec11169_2560_1_1364 c C i R (ec11169_2560_1_1104 C R) (ec11169_2560_1_1006 C R) ec11169_2560_1_860 ec11169_2560_1_679 (ec11169_2560_1_1370 c C i R (ec11169_2560_1_980 C R) (ec11169_2560_1_992 R) ec11169_2560_1_777 ec11169_2560_1_691 (ec11169_2560_1_1360 c C i R ec11169_2560_1_614 (ec11169_2560_1_980 C R) (ec11169_2560_1_1338 c C i R) (ec11169_2560_1_1358 c C i R)) (ec11169_2560_1_1360 c C i R ec11169_2560_1_243 (ec11169_2560_1_992 R) (ec11169_2560_1_1181 C R) (ec11169_2560_1_1421 c C i R))) (ec11169_2560_1_1362 c C i R ec11169_2560_1_141 (ec11169_2560_1_1006 C R) (ec11169_2560_1_1053 C R) (ec11169_2560_1_1423 c C i R)) (ec11169_2560_1_1383 C R)))

private theorem ec11169_2560_1_1474 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) ec11169_2560_1_918 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add ec11169_2560_1_921 ec11169_2560_1_918) (Bool.or Bool.false Bool.false) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1365 c C i R ec11169_2560_1_921 ec11169_2560_1_918 Bool.false Bool.false (ec11169_2560_1_1473 c C i R)

private theorem ec11169_2560_1_1475 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add ec11169_2560_1_922 ec11169_2560_1_939) (Bool.or Bool.false Bool.false) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1348 c C i R ec11169_2560_1_922 ec11169_2560_1_939 Bool.false Bool.false (ec11169_2560_1_1348 c C i R ec11169_2560_1_876 ec11169_2560_1_882 Bool.false Bool.false (ec11169_2560_1_1347 c C i R ec11169_2560_1_873 Bool.false (nat_lit 5242879999) (ec11169_2560_1_1350 c C i R (ec11169_2560_1_607 C) (ec11169_2560_1_586 C) ec11169_2560_1_760 ec11169_2560_1_753 (ec11169_2560_1_1345 c C i R ec11169_2560_1_561 (ec11169_2560_1_607 C) (ec11169_2560_1_1311 c C i R) (ec11169_2560_1_1404 c C i R)) (ec11169_2560_1_1342 c C i R ec11169_2560_1_523 (ec11169_2560_1_586 C) (ec11169_2560_1_1303 c C i R) (ec11169_2560_1_1409 c C i R)) (ec11169_2560_1_512 C))) (ec11169_2560_1_1347 c C i R ec11169_2560_1_881 Bool.false (nat_lit 5242879999) (ec11169_2560_1_1350 c C i R (ec11169_2560_1_500 C) (ec11169_2560_1_607 C) ec11169_2560_1_776 ec11169_2560_1_762 (ec11169_2560_1_1354 c C i R (ec11169_2560_1_467 C) ec11169_2560_1_771 (nat_lit 100) (ec11169_2560_1_1345 c C i R ec11169_2560_1_595 (ec11169_2560_1_467 C) (ec11169_2560_1_1326 c C i R) (ec11169_2560_1_1400 c C i R))) (ec11169_2560_1_1342 c C i R ec11169_2560_1_561 (ec11169_2560_1_607 C) (ec11169_2560_1_1311 c C i R) (ec11169_2560_1_1404 c C i R)) (ec11169_2560_1_819 C)))) (ec11169_2560_1_1348 c C i R ec11169_2560_1_892 ec11169_2560_1_923 Bool.false Bool.false (ec11169_2560_1_1347 c C i R ec11169_2560_1_889 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec11169_2560_1_1346 c C i R) (ec11169_2560_1_979 C R) (ec11169_2560_1_980 C R) ec11169_2560_1_774 ec11169_2560_1_779 (ec11169_2560_1_1345 c C i R ec11169_2560_1_605 (ec11169_2560_1_979 C R) (ec11169_2560_1_1328 c C i R) (ec11169_2560_1_1396 c C i R)) (ec11169_2560_1_1397 c C i R) (ec11169_2560_1_971 R C).2.2.1)) (ec11169_2560_1_1348 c C i R ec11169_2560_1_908 ec11169_2560_1_800 Bool.false Bool.false (ec11169_2560_1_1347 c C i R ec11169_2560_1_907 Bool.false (nat_lit 524287999999) (ec11169_2560_1_1350 c C i R (ec11169_2560_1_396 C) (ec11169_2560_1_467 C) ec11169_2560_1_859 ec11169_2560_1_772 (ec11169_2560_1_1353 c C i R (ec11169_2560_1_51 C) ec11169_2560_1_193 ec11169_2560_1_792 ec11169_2560_1_664 (ec11169_2560_1_1345 c C i R ec11169_2560_1_628 (ec11169_2560_1_51 C) (ec11169_2560_1_1337 c C i R) (ec11169_2560_1_1344 c C i R)) (ec11169_2560_1_1345 c C i R ec11169_2560_1_10 ec11169_2560_1_193 ec11169_2560_1_336 (ec11169_2560_1_1429 c C i R))) (ec11169_2560_1_1342 c C i R ec11169_2560_1_595 (ec11169_2560_1_467 C) (ec11169_2560_1_1326 c C i R) (ec11169_2560_1_1400 c C i R)) (ec11169_2560_1_117 C))) (ec11169_2560_1_1347 c C i R ec11169_2560_1_795 Bool.false (nat_lit 524287999999) (ec11169_2560_1_1355 c C i R (ec11169_2560_1_51 C) (nat_lit 0) ec11169_2560_1_790 (ec11169_2560_1_1351 c C i R) (ec11169_2560_1_1342 c C i R ec11169_2560_1_628 (ec11169_2560_1_51 C) (ec11169_2560_1_1337 c C i R) (ec11169_2560_1_1344 c C i R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules C).1))))

private theorem ec11169_2560_1_1476 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add ec11169_2560_1_849 ec11169_2560_1_758) Bool.false :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1369 c C i R (ec11169_2560_1_1024 i) (ec11169_2560_1_976 R) ec11169_2560_1_849 ec11169_2560_1_758 (ec11169_2560_1_1370 c C i R (ec11169_2560_1_1001 i) ec11169_2560_1_549 ec11169_2560_1_767 ec11169_2560_1_671 (ec11169_2560_1_1360 c C i R ec11169_2560_1_592 (ec11169_2560_1_1001 i) (ec11169_2560_1_1330 c C i R) (ec11169_2560_1_1398 c C i R)) (ec11169_2560_1_1375 c C i R (nat_lit 4) (ec11169_2560_1_1431 c C i R))) (ec11169_2560_1_1362 c C i R ec11169_2560_1_558 (ec11169_2560_1_976 R) (ec11169_2560_1_1323 c C i R) (ec11169_2560_1_1403 c C i R)) (ec11169_2560_1_1442 c C i genericMarker R a)

private theorem ec11169_2560_1_1477 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.mul (Nat.succ (nat_lit 655359999)) ec11169_2560_1_900) Bool.false :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1372 c C i R ec11169_2560_1_900 Bool.false (nat_lit 655359999) (ec11169_2560_1_1476 c C i genericMarker R a)

private theorem ec11169_2560_1_1478 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) ec11169_2560_1_872 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add ec11169_2560_1_902 ec11169_2560_1_872) (Bool.or Bool.false Bool.true) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1365 c C i R ec11169_2560_1_902 ec11169_2560_1_872 Bool.false Bool.true (ec11169_2560_1_1477 c C i genericMarker R a)

private theorem ec11169_2560_1_1479 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add ec11169_2560_1_855 ec11169_2560_1_759) Bool.false :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1349 c C i R (ec11169_2560_1_1024 i) (ec11169_2560_1_976 R) ec11169_2560_1_855 ec11169_2560_1_759 (ec11169_2560_1_1353 c C i R (ec11169_2560_1_1001 i) ec11169_2560_1_549 ec11169_2560_1_768 ec11169_2560_1_711 (ec11169_2560_1_1345 c C i R ec11169_2560_1_578 (ec11169_2560_1_1001 i) (ec11169_2560_1_1316 c C i R) (ec11169_2560_1_1402 c C i R)) (ec11169_2560_1_1354 c C i R ec11169_2560_1_529 ec11169_2560_1_692 (nat_lit 4) (ec11169_2560_1_1345 c C i R ec11169_2560_1_147 ec11169_2560_1_529 (ec11169_2560_1_1067 C R) (ec11169_2560_1_1424 c C i R)))) (ec11169_2560_1_1342 c C i R ec11169_2560_1_550 (ec11169_2560_1_976 R) (ec11169_2560_1_1306 c C i R) (ec11169_2560_1_1406 c C i R)) (ec11169_2560_1_1442 c C i genericMarker R a)

private theorem ec11169_2560_1_1480 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.mul (Nat.succ (nat_lit 4999)) ec11169_2560_1_904) Bool.false :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1347 c C i R ec11169_2560_1_904 Bool.false (nat_lit 4999) (ec11169_2560_1_1479 c C i genericMarker R a)

private theorem ec11169_2560_1_1481 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) ec11169_2560_1_929 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add ec11169_2560_1_906 ec11169_2560_1_929) (Bool.or Bool.false Bool.true) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1348 c C i R ec11169_2560_1_906 ec11169_2560_1_929 Bool.false Bool.true (ec11169_2560_1_1480 c C i genericMarker R a)

private theorem ec11169_2560_1_1482 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1160 C R) (Nat.add ec11169_2560_1_569 ec11169_2560_1_655) (Bool.or Bool.true Bool.true) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1467 c C i genericMarker R a (ec11169_2560_1_1186 C R (ec11169_2560_1_1018 C R) (ec11169_2560_1_990 C R) ec11169_2560_1_387 ec11169_2560_1_566 (ec11169_2560_1_1174 C R (ec11169_2560_1_989 C R) ec11169_2560_1_298 (nat_lit 65536) (ec11169_2560_1_1158 C R ec11169_2560_1_29 (ec11169_2560_1_989 C R) ec11169_2560_1_285 (ec11169_2560_1_1288 C R))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2560_1_1160 C R) (ec11169_2560_1_973 C R) ec11169_2560_1_196 ec11169_2560_1_381 ec11169_2560_1_280 (ec11169_2560_1_1171 C R ec11169_2560_1_91 (ec11169_2560_1_973 C R) (ec11169_2560_1_1042 C R) (ec11169_2560_1_1159 C R)) (ec11169_2560_1_1193 C R (nat_lit 1048576) (ec11169_2560_1_1335 C R))) (ec11169_2560_1_1441 c C i genericMarker R a))

private theorem ec11169_2560_1_1483 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → @LT.lt Real Real.instLT ec11169_2560_1_152 (ec11169_2560_1_973 C R) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1157890052) ec11169_2560_1_110 (ec11169_2560_1_1141 C R) (Nat.add ec11169_2560_1_569 ec11169_2560_1_655) ec11169_2560_1_152 (ec11169_2560_1_973 C R) (Nat.mul (nat_lit 288358400) ec11169_2560_1_251) (ec11169_2560_1_177 ec11169_2560_1_91) (ec11169_2560_1_1193 C R (nat_lit 288358400) (ec11169_2560_1_1335 C R)) (ec11169_2560_1_1158 C R ec11169_2560_1_91 (ec11169_2560_1_973 C R) (ec11169_2560_1_1042 C R) (ec11169_2560_1_1159 C R)) (nat_lit 0) ((by decide +kernel)) (ec11169_2560_1_1482 c C i genericMarker R a)

private theorem ec11169_2560_1_1484 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → @LE.le Real Real.instLE (ec11169_2560_1_973 C R) (ec11169_2560_1_1009 c C R) → @LT.lt Real Real.instLT ec11169_2560_1_152 (ec11169_2560_1_1009 c C R) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec11169_2560_1_152 (ec11169_2560_1_973 C R) (ec11169_2560_1_1009 c C R) (ec11169_2560_1_1483 c C i genericMarker R a)

private theorem ec11169_2560_1_1485 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add ec11169_2560_1_894 ec11169_2560_1_794) (Bool.or Bool.true Bool.false) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1472 c C i genericMarker R a (ec11169_2560_1_1372 c C i R ec11169_2560_1_785 Bool.false (nat_lit 655359999) (ec11169_2560_1_1369 c C i R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_980 C R) (nat_lit 0) ec11169_2560_1_775 (ec11169_2560_1_1363 c C i R) (ec11169_2560_1_1362 c C i R ec11169_2560_1_614 (ec11169_2560_1_980 C R) (ec11169_2560_1_1338 c C i R) (ec11169_2560_1_1358 c C i R)) (ec11169_2560_1_1437 c C i genericMarker R a)))

private theorem ec11169_2560_1_1486 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) ec11169_2560_1_936 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add ec11169_2560_1_915 ec11169_2560_1_936) (Bool.or Bool.true Bool.true) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1365 c C i R ec11169_2560_1_915 ec11169_2560_1_936 Bool.true Bool.true (ec11169_2560_1_1485 c C i genericMarker R a)

private theorem ec11169_2560_1_1487 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add ec11169_2560_1_832 ec11169_2560_1_925) (Bool.or Bool.false Bool.false) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1348 c C i R ec11169_2560_1_832 ec11169_2560_1_925 Bool.false Bool.false (ec11169_2560_1_1347 c C i R ec11169_2560_1_830 Bool.false (nat_lit 49) (ec11169_2560_1_1350 c C i R (ec11169_2560_1_1033 C R) (ec11169_2560_1_1003 C R) ec11169_2560_1_715 ec11169_2560_1_677 (ec11169_2560_1_1354 c C i R (ec11169_2560_1_1006 C R) ec11169_2560_1_701 (nat_lit 100) (ec11169_2560_1_1345 c C i R ec11169_2560_1_257 (ec11169_2560_1_1006 C R) (ec11169_2560_1_1122 C R) (ec11169_2560_1_1422 c C i R))) (ec11169_2560_1_1342 c C i R ec11169_2560_1_68 (ec11169_2560_1_1003 C R) ec11169_2560_1_552 (ec11169_2560_1_1427 c C i R)) (ec11169_2560_1_1297 C R))) (ec11169_2560_1_1456 c C i R)

private theorem ec11169_2560_1_1488 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add ec11169_2560_1_902 ec11169_2560_1_872) (Bool.or Bool.false Bool.true) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1478 c C i genericMarker R a (ec11169_2560_1_1372 c C i R ec11169_2560_1_867 Bool.true (nat_lit 655359999) (ec11169_2560_1_1371 c C i R (ec11169_2560_1_998 i) (ec11169_2560_1_1001 i) ec11169_2560_1_736 ec11169_2560_1_766 (ec11169_2560_1_1360 c C i R ec11169_2560_1_493 (ec11169_2560_1_998 i) (ec11169_2560_1_1286 c C R) (ec11169_2560_1_1412 c C i R)) (ec11169_2560_1_1362 c C i R ec11169_2560_1_592 (ec11169_2560_1_1001 i) (ec11169_2560_1_1330 c C i R) (ec11169_2560_1_1398 c C i R)) (ec11169_2560_1_1394 c C i genericMarker)))

private theorem ec11169_2560_1_1489 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add ec11169_2560_1_883 ec11169_2560_1_916) (Bool.or Bool.true Bool.true) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) ↦ ec11169_2560_1_1449 c C i R (ec11169_2560_1_1445 c C i genericMarker R)

private theorem ec11169_2560_1_1490 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add ec11169_2560_1_924 ec11169_2560_1_928) (Bool.or Bool.false Bool.false) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1463 c C i R (ec11169_2560_1_1365 c C i R ec11169_2560_1_912 ec11169_2560_1_844 Bool.false Bool.false (ec11169_2560_1_1372 c C i R ec11169_2560_1_910 Bool.false (nat_lit 687194767359999) (ec11169_2560_1_1368 c C i R (ec11169_2560_1_983 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add c (ec11169_2560_1_970 C R)) ec11169_2560_1_751 ec11169_2560_1_879 (ec11169_2560_1_1360 c C i R ec11169_2560_1_543 (ec11169_2560_1_983 c C R) (ec11169_2560_1_1314 c C i R) (ec11169_2560_1_1405 c C i R)) (ec11169_2560_1_1367 c C i R c (ec11169_2560_1_970 C R) ec11169_2560_1_763 ec11169_2560_1_770 (ec11169_2560_1_1362 c C i R ec11169_2560_1_574 c (ec11169_2560_1_1327 c C i R) (ec11169_2560_1_1401 c C i R)) (ec11169_2560_1_1362 c C i R ec11169_2560_1_601 (ec11169_2560_1_970 C R) (ec11169_2560_1_1334 c C i R) (ec11169_2560_1_1392 c C i R))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule c (ec11169_2560_1_970 C R)))) (ec11169_2560_1_1372 c C i R ec11169_2560_1_835 Bool.false (nat_lit 6553599) (ec11169_2560_1_1364 c C i R (ec11169_2560_1_1003 C R) (ec11169_2560_1_984 C R) ec11169_2560_1_666 ec11169_2560_1_745 (ec11169_2560_1_1360 c C i R ec11169_2560_1_65 (ec11169_2560_1_1003 C R) ec11169_2560_1_643 (ec11169_2560_1_1425 c C i R)) (ec11169_2560_1_1362 c C i R ec11169_2560_1_525 (ec11169_2560_1_984 C R) (ec11169_2560_1_1307 c C i R) (ec11169_2560_1_1408 c C i R)) (ec11169_2560_1_1382 C R))))

private theorem ec11169_2560_1_1491 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) ec11169_2560_1_948 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add ec11169_2560_1_934 ec11169_2560_1_948) (Bool.or Bool.true Bool.false) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) ↦ ec11169_2560_1_1348 c C i R ec11169_2560_1_934 ec11169_2560_1_948 Bool.true Bool.false (ec11169_2560_1_1489 c C i genericMarker R)

private theorem ec11169_2560_1_1492 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add ec11169_2560_1_921 ec11169_2560_1_918) (Bool.or Bool.false Bool.false) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1474 c C i R (ec11169_2560_1_1365 c C i R ec11169_2560_1_852 ec11169_2560_1_869 Bool.false Bool.false (ec11169_2560_1_1372 c C i R ec11169_2560_1_848 Bool.false (nat_lit 655359999) (ec11169_2560_1_1364 c C i R (ec11169_2560_1_976 R) (ec11169_2560_1_992 R) ec11169_2560_1_756 ec11169_2560_1_690 (ec11169_2560_1_1360 c C i R ec11169_2560_1_558 (ec11169_2560_1_976 R) (ec11169_2560_1_1323 c C i R) (ec11169_2560_1_1403 c C i R)) (ec11169_2560_1_1362 c C i R ec11169_2560_1_243 (ec11169_2560_1_992 R) (ec11169_2560_1_1181 C R) (ec11169_2560_1_1421 c C i R)) (ec11169_2560_1_1321 R))) (ec11169_2560_1_1372 c C i R ec11169_2560_1_865 Bool.false (nat_lit 655359999) (ec11169_2560_1_1369 c C i R (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) c) (ec11169_2560_1_965 c C) ec11169_2560_1_765 ec11169_2560_1_726 (ec11169_2560_1_1366 c C i R c ec11169_2560_1_761 (nat_lit 1048576) (ec11169_2560_1_1360 c C i R ec11169_2560_1_574 c (ec11169_2560_1_1327 c C i R) (ec11169_2560_1_1401 c C i R))) (ec11169_2560_1_1362 c C i R ec11169_2560_1_442 (ec11169_2560_1_965 c C) (ec11169_2560_1_1282 c C R) (ec11169_2560_1_1414 c C i R)) (ec11169_2560_1_805 c C c (ec11169_2560_1_798 c C (ec11169_2560_1_616 C) (ec11169_2560_1_33 c) (ec11169_2560_1_919 c C))).1)))

private theorem ec11169_2560_1_1493 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) ec11169_2560_1_945 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add ec11169_2560_1_942 ec11169_2560_1_945) (Bool.or Bool.false Bool.true) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1365 c C i R ec11169_2560_1_942 ec11169_2560_1_945 Bool.false Bool.true (ec11169_2560_1_1492 c C i R)

private theorem ec11169_2560_1_1494 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add ec11169_2560_1_909 ec11169_2560_1_935) (Bool.or Bool.false Bool.false) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1469 c C i R (ec11169_2560_1_1487 c C i R)

private theorem ec11169_2560_1_1495 :
    ∀ (c : Real) (C : Nat) (i R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) ec11169_2560_1_947 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add ec11169_2560_1_944 ec11169_2560_1_947) (Bool.or Bool.false Bool.true) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1348 c C i R ec11169_2560_1_944 ec11169_2560_1_947 Bool.false Bool.true (ec11169_2560_1_1494 c C i R)

private theorem ec11169_2560_1_1496 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add ec11169_2560_1_934 ec11169_2560_1_948) (Bool.or Bool.true Bool.false) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) ↦ ec11169_2560_1_1491 c C i genericMarker R (ec11169_2560_1_1475 c C i R)

private theorem ec11169_2560_1_1497 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) ec11169_2560_1_953 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.add ec11169_2560_1_950 ec11169_2560_1_953) (Bool.or Bool.true Bool.true) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) ↦ ec11169_2560_1_1348 c C i R ec11169_2560_1_950 ec11169_2560_1_953 Bool.true Bool.true (ec11169_2560_1_1496 c C i genericMarker R)

private theorem ec11169_2560_1_1503 :
    ∀ (c : Real) (C : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R)) ec11169_2560_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_241 ec11169_2560_1_14) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1385 c C R

private theorem ec11169_2560_1_1504 :
    ∀ (c : Real) (C : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1192 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1192 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1195 c C R

private theorem ec11169_2560_1_1505 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11534336012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336012) ec11169_2560_1_70 (ec11169_2560_1_1031 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11534336012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11534336012) ec11169_2560_1_70 (ec11169_2560_1_1031 c C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_70 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1078 c C R

private theorem ec11169_2560_1_1506 :
    ∀ (c : Real) (C : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1213 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1213 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1218 c C R

private theorem ec11169_2560_1_1507 :
    ∀ (c : Real) (C : Nat) (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1085 c C R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1085 c C R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1085 c C R) (Nat.add k l) (Bool.or s t) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1103 c C R

private theorem ec11169_2560_1_1508 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115343360520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115343360520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115343360520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_133 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1069 c C R

private theorem ec11169_2560_1_1509 :
    ∀ (c : Real) (C : Nat) (R : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1242 c C R) ec11169_2560_1_98 ec11169_2560_1_399 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1242 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2560_1_98) (Nat.mul n ec11169_2560_1_399) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1258 c C R

private theorem ec11169_2560_1_1511 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1143 c C R

private theorem ec11169_2560_1_1513 :
    ∀ (c : Real) (C : Nat) (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1213 c C R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1213 c C R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1213 c C R) (Nat.add k l) (Bool.or s t) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1220 c C R

private theorem ec11169_2560_1_1514 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_241 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1244 c C R

private theorem ec11169_2560_1_1515 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R) ec11169_2560_1_87 ec11169_2560_1_642 :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1230 c C R

private theorem ec11169_2560_1_1517 :
    ∀ (c : Real) (C : Nat) (R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1192 c C R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1192 c C R) (Nat.mul (Nat.succ n) k) s :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1200 c C R

private theorem ec11169_2560_1_1518 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R) ec11169_2560_1_32 ec11169_2560_1_570 :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1312 c C R

private theorem ec11169_2560_1_1519 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_149 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1148 c C R

private theorem ec11169_2560_1_1520 :
    ∀ (c : Real) (C : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1213 c C R) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1213 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1222 c C R

private theorem ec11169_2560_1_1521 :
    ∀ (c : Real) (C : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1213 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1213 c C R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1213 c C R) (Nat.add k l) Bool.true :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1221 c C R

private theorem ec11169_2560_1_1522 :
    ∀ (c : Real) (C : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R)) ec11169_2560_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_222 (nat_lit 1)) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1378 c C R

private theorem ec11169_2560_1_1523 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11534336120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11534336120) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_222 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1188 c C R

private theorem ec11169_2560_1_1525 :
    ∀ (c : Real) (C : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R)) ec11169_2560_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_133 (nat_lit 1)) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1299 c C R

private theorem ec11169_2560_1_1526 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11534336012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336012) ec11169_2560_1_70 (ec11169_2560_1_1031 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11534336012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11534336012) ec11169_2560_1_70 (ec11169_2560_1_1031 c C R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_70 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1076 c C R

private theorem ec11169_2560_1_1529 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336012) ec11169_2560_1_70 (ec11169_2560_1_1031 c C R) ec11169_2560_1_70 (ec11169_2560_1_1031 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1079 c C R

private theorem ec11169_2560_1_1530 :
    ∀ (c : Real) (C : Nat) (R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1213 c C R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1213 c C R) (Nat.mul (Nat.succ n) k) s :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1219 c C R

private theorem ec11169_2560_1_1531 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R) ec11169_2560_1_126 (ec11169_2560_1_1151 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1308 c C R

private theorem ec11169_2560_1_1532 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R) ec11169_2560_1_69 ec11169_2560_1_636 :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1325 c C R

private theorem ec11169_2560_1_1533 :
    ∀ (c : Real) (C : Nat) (R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1242 c C R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1242 c C R) (Nat.mul (Nat.succ n) k) s :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1252 c C R

private theorem ec11169_2560_1_1536 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336012) ec11169_2560_1_70 (ec11169_2560_1_1031 c C R) ec11169_2560_1_50 ec11169_2560_1_353 :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1236 c C R

private theorem ec11169_2560_1_1537 :
    ∀ (c : Real) (C : Nat) (R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1085 c C R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1085 c C R) (Nat.mul (Nat.succ n) k) s :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1091 c C R

private theorem ec11169_2560_1_1540 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R) ec11169_2560_1_112 (ec11169_2560_1_1028 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1300 c C R

private theorem ec11169_2560_1_1541 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11534336120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11534336120) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_222 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1187 c C R

private theorem ec11169_2560_1_1542 :
    ∀ (c : Real) (C : Nat) (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1242 c C R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1242 c C R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1242 c C R) (Nat.add k l) (Bool.or s t) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1250 c C R

private theorem ec11169_2560_1_1543 :
    ∀ (c : Real) (C : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1085 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1085 c C R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1085 c C R) (Nat.add k l) Bool.true :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1096 c C R

private theorem ec11169_2560_1_1544 :
    ∀ (c : Real) (C : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1085 c C R) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1085 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1097 c C R

private theorem ec11169_2560_1_1545 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1190 c C R

private theorem ec11169_2560_1_1546 :
    ∀ (c : Real) (C : Nat) (R : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec11169_2560_1_983 c C R) ec11169_2560_1_518) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2560_1_983 c C R) ec11169_2560_1_518) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1013 c C R

private theorem ec11169_2560_1_1547 :
    ∀ (c : Real) (C : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1085 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1085 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1101 c C R

private theorem ec11169_2560_1_1548 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1792520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1792520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1792520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_252 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1215 c C R

private theorem ec11169_2560_1_1549 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1081 c C R

private theorem ec11169_2560_1_1552 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_241 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1245 c C R

private theorem ec11169_2560_1_1553 :
    ∀ (c : Real) (C : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1073 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1073 c C R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1073 c C R) (Nat.add k l) Bool.true :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1095 c C R

private theorem ec11169_2560_1_1554 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_149 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1146 c C R

private theorem ec11169_2560_1_1555 :
    ∀ (c : Real) (C : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1192 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1192 c C R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1192 c C R) (Nat.add k l) Bool.true :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1194 c C R

private theorem ec11169_2560_1_1556 :
    ∀ (c : Real) (C : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R)) ec11169_2560_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_252 ec11169_2560_1_24) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1381 c C R

private theorem ec11169_2560_1_1557 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1217 c C R

private theorem ec11169_2560_1_1561 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1248 c C R

private theorem ec11169_2560_1_1562 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R) ec11169_2560_1_14 (ec11169_2560_1_1082 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1386 c C R

private theorem ec11169_2560_1_1565 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115343360520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115343360520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115343360520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_133 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1089 c C R

private theorem ec11169_2560_1_1566 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R) ec11169_2560_1_24 (ec11169_2560_1_1077 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1380 c C R

private theorem ec11169_2560_1_1567 :
    ∀ (c : Real) (C : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R) ec11169_2560_1_122 (ec11169_2560_1_1149 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1329 c C R

private theorem ec11169_2560_1_1568 :
    ∀ (c : Real) (C : Nat) (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1192 c C R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1192 c C R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1192 c C R) (Nat.add k l) (Bool.or s t) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1198 c C R

private theorem ec11169_2560_1_1570 :
    ∀ (c : Real) (C : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R)) (ec11169_2560_1_983 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_149 ec11169_2560_1_32) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1313 c C R

private theorem ec11169_2560_1_1571 :
    ∀ (c : Real) (C : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1242 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1242 c C R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1242 c C R) (Nat.add k l) Bool.true :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1251 c C R

private theorem ec11169_2560_1_1572 :
    ∀ (c : Real) (C : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1242 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1242 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1253 c C R

private theorem ec11169_2560_1_1573 :
    ∀ (c : Real) (C : Nat) (R : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1192 c C R) ec11169_2560_1_98 ec11169_2560_1_312 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1192 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec11169_2560_1_98) (Nat.mul n ec11169_2560_1_312) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1211 c C R

private theorem ec11169_2560_1_1574 :
    ∀ (c : Real) (C : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1792520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1792520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1792520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_252 d) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1214 c C R

private theorem ec11169_2560_1_1575 :
    ∀ (c : Real) (C : Nat) (i R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_638 d) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1342 c C i R

private theorem ec11169_2560_1_1576 :
    ∀ (c : Real) (C : Nat) (i R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add k l) Bool.true :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1371 c C i R

private theorem ec11169_2560_1_1577 :
    ∀ (c : Real) (C : Nat) (i R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_629 d) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1360 c C i R

private theorem ec11169_2560_1_1578 :
    ∀ (c : Real) (C : Nat) (i R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.mul (Nat.succ n) k) s :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1372 c C i R

private theorem ec11169_2560_1_1579 :
    ∀ (c : Real) (C : Nat) (i R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_2560_1_629 d) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1362 c C i R

private theorem ec11169_2560_1_1580 :
    ∀ (c : Real) (C : Nat) (i R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_2560_1_638 d) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1345 c C i R

private theorem ec11169_2560_1_1581 :
    ∀ (c : Real) (C : Nat) (i R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1361 c C i R) (Nat.add k l) (Bool.or s t) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1365 c C i R

private theorem ec11169_2560_1_1582 :
    ∀ (c : Real) (C : Nat) (i R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec11169_2560_1_1361 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1366 c C i R

private theorem ec11169_2560_1_1583 :
    ∀ (c : Real) (C : Nat) (i R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec11169_2560_1_1346 c C i R) (Nat.mul (Nat.succ n) k) s :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ ec11169_2560_1_1347 c C i R

private theorem ec11169_2560_1_1584 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (Real.log R) (ec11169_2560_1_556 C)) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ ec11169_2560_1_1439 c C i genericMarker R a

private theorem ec11169_2560_1_1585 :
    ∀ (c : Real) (C : Nat) (R : Real), Not (ec11169_2560_1_17 (ec11169_2560_1_1009 c C R) (ec11169_2560_1_973 C R)) → @LT.lt Real Real.instLT (ec11169_2560_1_1502 C R) (ec11169_2560_1_1528 c C R) :=
  fun (c : Real) (C : Nat) (R : Real) (h : Not (ec11169_2560_1_17 (ec11169_2560_1_1009 c C R) (ec11169_2560_1_973 C R))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec11169_2560_1_1528 c C R) (ec11169_2560_1_1502 C R) h

private theorem ec11169_2560_1_1586 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → Not (ec11169_2560_1_17 (ec11169_2560_1_1009 c C R) (ec11169_2560_1_973 C R)) → @LT.lt Real Real.instLT ec11169_2560_1_198 (ec11169_2560_1_1538 c C R) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) (h : Not (ec11169_2560_1_17 (ec11169_2560_1_1009 c C R) (ec11169_2560_1_973 C R))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R) (Nat.add ec11169_2560_1_594 ec11169_2560_1_818) ec11169_2560_1_198 (ec11169_2560_1_1538 c C R) (Nat.mul (nat_lit 2883583993) ec11169_2560_1_312) (Nat.mul (nat_lit 10) ec11169_2560_1_463) (ec11169_2560_1_1573 c C R (nat_lit 2883583993) (ec11169_2560_1_1522 c C R)) (ec11169_2560_1_1504 c C R (ec11169_2560_1_1563 c C R) ec11169_2560_1_463 (nat_lit 10) (ec11169_2560_1_1523 c C R ec11169_2560_1_69 (ec11169_2560_1_1563 c C R) ec11169_2560_1_636 (ec11169_2560_1_1540 c C R))) (nat_lit 0) ((by decide +kernel)) (ec11169_2560_1_1568 c C R ec11169_2560_1_594 ec11169_2560_1_818 Bool.true Bool.true (ec11169_2560_1_1555 c C R ec11169_2560_1_538 ec11169_2560_1_197 ec11169_2560_1_458 ec11169_2560_1_373 (ec11169_2560_1_1504 c C R ec11169_2560_1_529 ec11169_2560_1_371 (nat_lit 10) (ec11169_2560_1_1523 c C R ec11169_2560_1_34 ec11169_2560_1_529 ec11169_2560_1_284 (ec11169_2560_1_1532 c C R))) (ec11169_2560_1_1573 c C R (nat_lit 7) (ec11169_2560_1_1522 c C R)) ec11169_2560_1_951) (ec11169_2560_1_1568 c C R ec11169_2560_1_620 ec11169_2560_1_720 Bool.true Bool.false (ec11169_2560_1_1517 c C R ec11169_2560_1_608 Bool.true (nat_lit 9) (ec11169_2560_1_1555 c C R ec11169_2560_1_152 (ec11169_2560_1_1528 c C R) ec11169_2560_1_404 ec11169_2560_1_480 (ec11169_2560_1_1504 c C R ec11169_2560_1_98 ec11169_2560_1_286 (nat_lit 288358400) (ec11169_2560_1_1523 c C R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11534336120)) (ec11169_2560_1_1340 c C R))) (ec11169_2560_1_1541 c C R ec11169_2560_1_112 (ec11169_2560_1_1528 c C R) (ec11169_2560_1_1524 c C R) (ec11169_2560_1_1545 c C R)) (ec11169_2560_1_1484 c C i genericMarker R a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec11169_2560_1_1502 C R) (ec11169_2560_1_1528 c C R) (ec11169_2560_1_1585 c C R h))))) (ec11169_2560_1_1517 c C R ec11169_2560_1_708 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec11169_2560_1_1560 c C R) (ec11169_2560_1_1528 c C R) (ec11169_2560_1_1550 c C R) ec11169_2560_1_491 ec11169_2560_1_590 (ec11169_2560_1_1523 c C R ec11169_2560_1_112 (ec11169_2560_1_1528 c C R) (ec11169_2560_1_1524 c C R) (ec11169_2560_1_1545 c C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2560_1_1560 c C R) (ec11169_2560_1_1563 c C R) ec11169_2560_1_529 ec11169_2560_1_441 ec11169_2560_1_392 (ec11169_2560_1_1541 c C R ec11169_2560_1_69 (ec11169_2560_1_1563 c C R) ec11169_2560_1_636 (ec11169_2560_1_1540 c C R)) (ec11169_2560_1_1541 c C R ec11169_2560_1_34 ec11169_2560_1_529 ec11169_2560_1_284 (ec11169_2560_1_1532 c C R))) (ec11169_2560_1_1546 c C R)))))

private theorem ec11169_2560_1_1587 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → Not (ec11169_2560_1_17 (ec11169_2560_1_1009 c C R) (ec11169_2560_1_973 C R)) → False :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) (h : Not (ec11169_2560_1_17 (ec11169_2560_1_1009 c C R) (ec11169_2560_1_973 C R))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R) (Nat.add ec11169_2560_1_950 ec11169_2560_1_953) (ec11169_2560_1_1497 c C i genericMarker R (ec11169_2560_1_1495 c C i R (ec11169_2560_1_1444 c C i genericMarker R a (ec11169_2560_1_1481 c C i genericMarker R a (ec11169_2560_1_1348 c C i R ec11169_2560_1_871 ec11169_2560_1_905 Bool.true Bool.false (ec11169_2560_1_1583 c C i R ec11169_2560_1_866 Bool.true (nat_lit 4999) (ec11169_2560_1_1352 c C i R (ec11169_2560_1_998 i) (ec11169_2560_1_1001 i) ec11169_2560_1_735 ec11169_2560_1_764 (ec11169_2560_1_1580 c C i R ec11169_2560_1_436 (ec11169_2560_1_998 i) (ec11169_2560_1_1260 c C R) (ec11169_2560_1_1415 c C i R)) (ec11169_2560_1_1575 c C i R ec11169_2560_1_578 (ec11169_2560_1_1001 i) (ec11169_2560_1_1316 c C i R) (ec11169_2560_1_1402 c C i R)) (ec11169_2560_1_1394 c C i genericMarker))) (ec11169_2560_1_1583 c C i R ec11169_2560_1_903 Bool.false (nat_lit 49) (ec11169_2560_1_1349 c C i R (ec11169_2560_1_1499 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2560_1_1500 C R) ec11169_2560_1_546) ec11169_2560_1_741 ec11169_2560_1_864 (ec11169_2560_1_1580 c C i R ec11169_2560_1_488 (ec11169_2560_1_1499 C R) (ec11169_2560_1_1283 c C i R) (ec11169_2560_1_1413 c C i R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2560_1_1346 c C i R) (ec11169_2560_1_1500 C R) ec11169_2560_1_546 ec11169_2560_1_773 ec11169_2560_1_703 (ec11169_2560_1_1575 c C i R ec11169_2560_1_605 (ec11169_2560_1_1500 C R) (ec11169_2560_1_1328 c C i R) (ec11169_2560_1_1396 c C i R)) (ec11169_2560_1_1356 c C i R (nat_lit 2) (ec11169_2560_1_1426 c C i R))) (ec11169_2560_1_88 (nat_lit 2) (ec11169_2560_1_1502 C R) (ec11169_2560_1_1501 C R) (ec11169_2560_1_1584 c C i genericMarker R a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R) (Nat.add ec11169_2560_1_949 ec11169_2560_1_952) (ec11169_2560_1_1502 C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec11169_2560_1_1501 C R)) ec11169_2560_1_709 (Nat.mul (nat_lit 4) ec11169_2560_1_769) (ec11169_2560_1_1420 c C i R) (ec11169_2560_1_1582 c C i R (ec11169_2560_1_1501 C R) ec11169_2560_1_769 (nat_lit 4) (ec11169_2560_1_1577 c C i R ec11169_2560_1_601 (ec11169_2560_1_1501 C R) (ec11169_2560_1_1334 c C i R) (ec11169_2560_1_1392 c C i R))) (nat_lit 171798691839999) ((by decide +kernel)) Bool.true (ec11169_2560_1_1581 c C i R ec11169_2560_1_949 ec11169_2560_1_952 Bool.true Bool.true (ec11169_2560_1_1581 c C i R ec11169_2560_1_931 ec11169_2560_1_943 Bool.true Bool.false (ec11169_2560_1_1454 c C i R (ec11169_2560_1_1581 c C i R ec11169_2560_1_838 ec11169_2560_1_851 Bool.true Bool.true (ec11169_2560_1_1578 c C i R ec11169_2560_1_833 Bool.true (nat_lit 171798691840099) (ec11169_2560_1_1576 c C i R (ec11169_2560_1_1502 C R) (ec11169_2560_1_1528 c C R) ec11169_2560_1_705 ec11169_2560_1_714 (ec11169_2560_1_1577 c C i R ec11169_2560_1_293 (ec11169_2560_1_1502 C R) (ec11169_2560_1_1228 C R) (ec11169_2560_1_1418 c C i R)) (ec11169_2560_1_1579 c C i R ec11169_2560_1_410 (ec11169_2560_1_1528 c C R) (ec11169_2560_1_1259 C R) (ec11169_2560_1_1416 c C i R)) (ec11169_2560_1_1585 c C R h))) (ec11169_2560_1_1578 c C i R ec11169_2560_1_847 Bool.true (nat_lit 655359999) (ec11169_2560_1_1576 c C i R (ec11169_2560_1_1498 c C) (ec11169_2560_1_998 i) ec11169_2560_1_728 ec11169_2560_1_737 (ec11169_2560_1_1577 c C i R ec11169_2560_1_442 (ec11169_2560_1_1498 c C) (ec11169_2560_1_1282 c C R) (ec11169_2560_1_1414 c C i R)) (ec11169_2560_1_1579 c C i R ec11169_2560_1_493 (ec11169_2560_1_998 i) (ec11169_2560_1_1286 c C R) (ec11169_2560_1_1412 c C i R)) (ec11169_2560_1_1280 c C i genericMarker))))) (ec11169_2560_1_1490 c C i R)) (ec11169_2560_1_1493 c C i R (ec11169_2560_1_1486 c C i genericMarker R a (ec11169_2560_1_1581 c C i R ec11169_2560_1_843 ec11169_2560_1_927 Bool.true Bool.true (ec11169_2560_1_1578 c C i R ec11169_2560_1_836 Bool.true (nat_lit 515396075519899) (ec11169_2560_1_1576 c C i R ec11169_2560_1_176 (ec11169_2560_1_1563 c C R) ec11169_2560_1_650 ec11169_2560_1_752 (ec11169_2560_1_1582 c C i R ec11169_2560_1_98 ec11169_2560_1_644 (nat_lit 18446744073709551616) (ec11169_2560_1_1577 c C i R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38029518006839503357579552279758000)) (ec11169_2560_1_1432 c C i R))) (ec11169_2560_1_1407 c C i R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec11169_2560_1_1563 c C R) ec11169_2560_1_176 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec11169_2560_1_1563 c C R) ec11169_2560_1_176) (ec11169_2560_1_1551 c C R) ec11169_2560_1_612 (ec11169_2560_1_99 (ec11169_2560_1_1563 c C R) ec11169_2560_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 11534336012) ec11169_2560_1_70 (ec11169_2560_1_1031 c C R) (Nat.add ec11169_2560_1_524 ec11169_2560_1_360) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_1563 c C R) (nat_lit 0) (ec11169_2560_1_95 ec11169_2560_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_2560_1_1569 c C R)) (ec11169_2560_1_1505 c C R ec11169_2560_1_50 (ec11169_2560_1_1563 c C R) ec11169_2560_1_353 (ec11169_2560_1_1529 c C R)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1569 c C R) ec11169_2560_1_524 ec11169_2560_1_360 Bool.true Bool.true (ec11169_2560_1_1553 c C R ec11169_2560_1_198 (ec11169_2560_1_1538 c C R) ec11169_2560_1_204 ec11169_2560_1_345 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1569 c C R) ec11169_2560_1_98 ec11169_2560_1_134 (nat_lit 2883583993) (ec11169_2560_1_1505 c C R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11534336012)) (ec11169_2560_1_1536 c C R))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec11169_2560_1_1569 c C R) (ec11169_2560_1_1563 c C R) ec11169_2560_1_210 (nat_lit 10) (ec11169_2560_1_1526 c C R ec11169_2560_1_50 (ec11169_2560_1_1563 c C R) ec11169_2560_1_353 (ec11169_2560_1_1529 c C R))) (ec11169_2560_1_1586 c C i genericMarker R a h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec11169_2560_1_1569 c C R) ec11169_2560_1_233 Bool.true (nat_lit 2883583992) (ec11169_2560_1_1553 c C R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_98 (nat_lit 0) ec11169_2560_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2560_1_1569 c C R)) (ec11169_2560_1_1526 c C R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11534336012)) (ec11169_2560_1_1536 c C R)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R) (Nat.add ec11169_2560_1_749 ec11169_2560_1_723) ec11169_2560_1_612 (ec11169_2560_1_1551 c C R) (Nat.add ec11169_2560_1_446 ec11169_2560_1_503) (ec11169_2560_1_272 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2560_1_1512 c C R) ec11169_2560_1_184 ec11169_2560_1_535 ec11169_2560_1_446 ec11169_2560_1_503 (ec11169_2560_1_1548 c C R ec11169_2560_1_83 ec11169_2560_1_184 (ec11169_2560_1_1510 c C R) (ec11169_2560_1_1531 c C R)) (ec11169_2560_1_1520 c C R ec11169_2560_1_529 ec11169_2560_1_482 (nat_lit 64) (ec11169_2560_1_1548 c C R ec11169_2560_1_126 ec11169_2560_1_529 (ec11169_2560_1_1535 c C R) (ec11169_2560_1_1557 c C R)))) (ec11169_2560_1_1574 c C R (nat_lit 1) (ec11169_2560_1_1551 c C R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1792520)) (ec11169_2560_1_1566 c C R)) (nat_lit 99) ((by decide +kernel)) (ec11169_2560_1_1513 c C R ec11169_2560_1_749 ec11169_2560_1_723 Bool.true Bool.true (ec11169_2560_1_1513 c C R ec11169_2560_1_519 ec11169_2560_1_646 Bool.false Bool.true (ec11169_2560_1_1530 c C R ec11169_2560_1_476 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2560_1_1512 c C R) ec11169_2560_1_184 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_440 (nat_lit 0) (ec11169_2560_1_1574 c C R ec11169_2560_1_83 ec11169_2560_1_184 (ec11169_2560_1_1510 c C R) (ec11169_2560_1_1531 c C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec11169_2560_1_1512 c C R)) ec11169_2560_1_364)) (ec11169_2560_1_1530 c C R ec11169_2560_1_626 Bool.true (nat_lit 639) (ec11169_2560_1_1521 c C R ec11169_2560_1_538 ec11169_2560_1_197 ec11169_2560_1_507 ec11169_2560_1_435 (ec11169_2560_1_1506 c C R ec11169_2560_1_529 ec11169_2560_1_471 (nat_lit 10) (ec11169_2560_1_1574 c C R ec11169_2560_1_126 ec11169_2560_1_529 (ec11169_2560_1_1535 c C R) (ec11169_2560_1_1557 c C R))) (ec11169_2560_1_1520 c C R ec11169_2560_1_98 ec11169_2560_1_393 (nat_lit 7) (ec11169_2560_1_1556 c C R)) ec11169_2560_1_951))) (ec11169_2560_1_1513 c C R ec11169_2560_1_611 ec11169_2560_1_499 Bool.true Bool.true (ec11169_2560_1_1530 c C R ec11169_2560_1_593 Bool.true (nat_lit 9) (ec11169_2560_1_1521 c C R ec11169_2560_1_183 (ec11169_2560_1_1516 c C R) ec11169_2560_1_449 ec11169_2560_1_407 (ec11169_2560_1_1506 c C R ec11169_2560_1_98 ec11169_2560_1_401 (nat_lit 44153) (ec11169_2560_1_1574 c C R ec11169_2560_1_24 ec11169_2560_1_98 (ec11169_2560_1_1077 c C R) (ec11169_2560_1_1339 c C R))) (ec11169_2560_1_1520 c C R (ec11169_2560_1_1551 c C R) ec11169_2560_1_290 (nat_lit 10) (ec11169_2560_1_1548 c C R (nat_lit 1) (ec11169_2560_1_1551 c C R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1792520)) (ec11169_2560_1_1566 c C R))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R) (Nat.add ec11169_2560_1_615 ec11169_2560_1_820) ec11169_2560_1_183 (ec11169_2560_1_1516 c C R) (Nat.mul (nat_lit 44153) ec11169_2560_1_399) (Nat.mul (nat_lit 10) ec11169_2560_1_320) (ec11169_2560_1_1509 c C R (nat_lit 44153) (ec11169_2560_1_1503 c C R)) (ec11169_2560_1_1572 c C R (ec11169_2560_1_1551 c C R) ec11169_2560_1_320 (nat_lit 10) (ec11169_2560_1_1552 c C R (nat_lit 1) (ec11169_2560_1_1551 c C R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 176760)) (ec11169_2560_1_1562 c C R))) (nat_lit 0) ((by decide +kernel)) (ec11169_2560_1_1542 c C R ec11169_2560_1_615 ec11169_2560_1_820 Bool.true Bool.true (ec11169_2560_1_1571 c C R ec11169_2560_1_538 ec11169_2560_1_197 ec11169_2560_1_479 ec11169_2560_1_443 (ec11169_2560_1_1572 c C R ec11169_2560_1_529 ec11169_2560_1_462 (nat_lit 10) (ec11169_2560_1_1552 c C R ec11169_2560_1_74 ec11169_2560_1_529 (ec11169_2560_1_1559 c C R) (ec11169_2560_1_1567 c C R))) (ec11169_2560_1_1509 c C R (nat_lit 7) (ec11169_2560_1_1503 c C R)) ec11169_2560_1_951) (ec11169_2560_1_1542 c C R ec11169_2560_1_631 ec11169_2560_1_721 Bool.true Bool.false (ec11169_2560_1_1533 c C R ec11169_2560_1_617 Bool.true (nat_lit 9) (ec11169_2560_1_1571 c C R ec11169_2560_1_158 (ec11169_2560_1_1527 c C R) ec11169_2560_1_438 ec11169_2560_1_497 (ec11169_2560_1_1572 c C R ec11169_2560_1_98 ec11169_2560_1_412 (nat_lit 4416) (ec11169_2560_1_1552 c C R ec11169_2560_1_14 ec11169_2560_1_98 (ec11169_2560_1_1082 c C R) (ec11169_2560_1_1379 c C R))) (ec11169_2560_1_1514 c C R ec11169_2560_1_122 (ec11169_2560_1_1527 c C R) (ec11169_2560_1_1564 c C R) (ec11169_2560_1_1561 c C R)) (ec11169_2560_1_1464 c C i genericMarker R a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec11169_2560_1_1499 C R) (ec11169_2560_1_1527 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec11169_2560_1_1502 C R) (ec11169_2560_1_1528 c C R) (ec11169_2560_1_1585 c C R h) (ec11169_2560_1_1584 c C i genericMarker R a)))))) (ec11169_2560_1_1533 c C R ec11169_2560_1_706 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2560_1_1558 c C R) (ec11169_2560_1_1527 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2560_1_1551 c C R) ec11169_2560_1_540) ec11169_2560_1_475 ec11169_2560_1_589 (ec11169_2560_1_1552 c C R ec11169_2560_1_122 (ec11169_2560_1_1527 c C R) (ec11169_2560_1_1564 c C R) (ec11169_2560_1_1561 c C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2560_1_1558 c C R) (ec11169_2560_1_1551 c C R) ec11169_2560_1_540 ec11169_2560_1_289 ec11169_2560_1_486 (ec11169_2560_1_1514 c C R (nat_lit 1) (ec11169_2560_1_1551 c C R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 176760)) (ec11169_2560_1_1562 c C R)) (ec11169_2560_1_1249 c C R ec11169_2560_1_529 ec11169_2560_1_444 (nat_lit 1) (ec11169_2560_1_1514 c C R ec11169_2560_1_74 ec11169_2560_1_529 (ec11169_2560_1_1559 c C R) (ec11169_2560_1_1567 c C R)))) (ec11169_2560_1_88 (nat_lit 1) (ec11169_2560_1_1528 c C R) (ec11169_2560_1_1563 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec11169_2560_1_1502 C R) (ec11169_2560_1_1528 c C R) (ec11169_2560_1_1440 c C i genericMarker R a) (ec11169_2560_1_1585 c C R h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R) (Nat.add ec11169_2560_1_624 ec11169_2560_1_521) (ec11169_2560_1_1528 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec11169_2560_1_1563 c C R)) (ec11169_2560_1_151 ec11169_2560_1_71) (Nat.mul (nat_lit 2) ec11169_2560_1_278) (ec11169_2560_1_1554 c C R ec11169_2560_1_71 (ec11169_2560_1_1528 c C R) (ec11169_2560_1_1534 c C R) (ec11169_2560_1_1511 c C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec11169_2560_1_1539 c C R) (ec11169_2560_1_1563 c C R) ec11169_2560_1_278 (nat_lit 2) (ec11169_2560_1_1519 c C R ec11169_2560_1_32 (ec11169_2560_1_1563 c C R) ec11169_2560_1_570 (ec11169_2560_1_1285 c C R))) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec11169_2560_1_1539 c C R) ec11169_2560_1_624 ec11169_2560_1_521 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec11169_2560_1_1539 c C R) (ec11169_2560_1_1528 c C R) (ec11169_2560_1_1550 c C R) ec11169_2560_1_403 ec11169_2560_1_528 (ec11169_2560_1_1519 c C R ec11169_2560_1_71 (ec11169_2560_1_1528 c C R) (ec11169_2560_1_1534 c C R) (ec11169_2560_1_1511 c C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec11169_2560_1_1539 c C R) (ec11169_2560_1_1563 c C R) ec11169_2560_1_529 ec11169_2560_1_310 ec11169_2560_1_248 (ec11169_2560_1_1570 c C R) (ec11169_2560_1_1554 c C R (nat_lit 1) ec11169_2560_1_529 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec11169_2560_1_1518 c C R))) (ec11169_2560_1_1546 c C R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec11169_2560_1_1539 c C R) ec11169_2560_1_529 (ec11169_2560_1_1563 c C R) ec11169_2560_1_213 ec11169_2560_1_310 (ec11169_2560_1_1519 c C R (nat_lit 1) ec11169_2560_1_529 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec11169_2560_1_1518 c C R)) (ec11169_2560_1_1570 c C R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R) (Nat.add ec11169_2560_1_583 ec11169_2560_1_696) ec11169_2560_1_529 (ec11169_2560_1_1563 c C R) (ec11169_2560_1_170 ec11169_2560_1_18) (ec11169_2560_1_159 ec11169_2560_1_87) (ec11169_2560_1_1508 c C R ec11169_2560_1_18 ec11169_2560_1_529 ec11169_2560_1_303 (ec11169_2560_1_1515 c C R)) (ec11169_2560_1_1565 c C R ec11169_2560_1_87 (ec11169_2560_1_1563 c C R) ec11169_2560_1_642 (ec11169_2560_1_1549 c C R)) (nat_lit 99) ((by decide +kernel)) Bool.true (ec11169_2560_1_1507 c C R ec11169_2560_1_583 ec11169_2560_1_696 Bool.true Bool.true (ec11169_2560_1_1537 c C R ec11169_2560_1_562 Bool.true (nat_lit 9) (ec11169_2560_1_1543 c C R ec11169_2560_1_538 ec11169_2560_1_197 ec11169_2560_1_386 ec11169_2560_1_276 (ec11169_2560_1_1547 c C R ec11169_2560_1_529 ec11169_2560_1_304 (nat_lit 10) (ec11169_2560_1_1565 c C R ec11169_2560_1_18 ec11169_2560_1_529 ec11169_2560_1_303 (ec11169_2560_1_1515 c C R))) (ec11169_2560_1_1544 c C R ec11169_2560_1_98 ec11169_2560_1_234 (nat_lit 7) (ec11169_2560_1_1525 c C R)) ec11169_2560_1_951)) (ec11169_2560_1_1507 c C R ec11169_2560_1_600 ec11169_2560_1_427 Bool.true Bool.true (ec11169_2560_1_1537 c C R ec11169_2560_1_581 Bool.true (nat_lit 9) (ec11169_2560_1_1543 c C R ec11169_2560_1_198 (ec11169_2560_1_1538 c C R) ec11169_2560_1_311 ec11169_2560_1_432 (ec11169_2560_1_1547 c C R ec11169_2560_1_98 ec11169_2560_1_230 (nat_lit 2883583993) (ec11169_2560_1_1565 c C R (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115343360520)) (ec11169_2560_1_1279 c C R))) (ec11169_2560_1_1544 c C R (ec11169_2560_1_1563 c C R) ec11169_2560_1_375 (nat_lit 10) (ec11169_2560_1_1508 c C R ec11169_2560_1_87 (ec11169_2560_1_1563 c C R) ec11169_2560_1_642 (ec11169_2560_1_1549 c C R))) (ec11169_2560_1_1586 c C i genericMarker R a h))) (ec11169_2560_1_1537 c C R ec11169_2560_1_322 Bool.true (nat_lit 28835839859) (ec11169_2560_1_1543 c C R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_98 (nat_lit 0) ec11169_2560_1_234 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2560_1_1085 c C R)) (ec11169_2560_1_1525 c C R) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))))))))) (ec11169_2560_1_1530 c C R ec11169_2560_1_437 Bool.true (nat_lit 437049) (ec11169_2560_1_1521 c C R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec11169_2560_1_98 (nat_lit 0) ec11169_2560_1_393 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec11169_2560_1_1512 c C R)) (ec11169_2560_1_1556 c C R) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))) (ec11169_2560_1_1488 c C i genericMarker R a)))))))))))))) ((by decide +kernel))

private theorem ec11169_2560_1_1588 :
    ∀ (c : Real) (C : Nat) (i : Real), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i → ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R → ec11169_2560_1_17 (ec11169_2560_1_1009 c C R) (ec11169_2560_1_973 C R) :=
  fun (c : Real) (C : Nat) (i : Real) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Real ec11169_2560_1_3 (ec11169_2560_1_932 c C) i) (R : Real) (a : ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log i)) ec11169_2560_1_82) R) ↦ @Classical.byContradiction (ec11169_2560_1_17 (ec11169_2560_1_1009 c C R) (ec11169_2560_1_973 C R)) (ec11169_2560_1_1587 c C i genericMarker R a)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma margin_ok (c : ℝ) (C : ℕ) :
    ∀ᶠ m : ℝ in Filter.atTop, ∀ R : ℝ, (1 + log m) ^ 20 ≤ R →
      c + (log R) ^ C + log 2 ≤ (log R) ^ (D C) := by
  exact (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.enter Real ec11169_2560_1_3 (fun (m : Real) ↦ ∀ (R : Real), ec11169_2560_1_17 (ec11169_2560_1_367 (ec11169_2560_1_368 (Real.log m)) ec11169_2560_1_82) R → ec11169_2560_1_17 (ec11169_2560_1_127 (ec11169_2560_1_181 c (ec11169_2560_1_367 (Real.log R) C)) ec11169_2560_1_518) (ec11169_2560_1_367 (Real.log R) (ec11169_2560_1_556 C))) (ec11169_2560_1_932 c C) (ec11169_2560_1_1588 c C))

lemma eventually_size_q846_oai (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (C B₀ : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, ∃ sz : Size Q s C, B₀ ≤ sz.B := by
  filter_upwards [Scale.tendsto_b.eventually (slack_ok_q846 Q sa C B₀),
    Scale.tendsto_m_real.eventually (margin_ok Q.C C)] with s h mar
  obtain ⟨hle, hq', hb, hm, hp, hw, hC, hc⟩ := h s.m s.m_eq
  exact ⟨⟨slack C s.m, hq, hq', hb, hm, hp, hw, hC, hc,
    fun d => mar d.R d.R_lower⟩, hle⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.eventually_size_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.eventually_size_q846_oai
