-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23720_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:52:35.010386+00:00
-- url     : https://prove2.me/submissions/558a4cbf-204f-4555-ab6d-4a51253b3a28

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Definitions.hex_87.hex_a7.Def_OAIQ841OZ011
import Definitions.hex_f0.hex_3e.Def_OAIQ841OZ025
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_0a.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s841
import Theorems.hex_49.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_s841
import Theorems.hex_36.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s841
import Theorems.hex_55.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s841
import Theorems.hex_d9.hex_4d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s841
import Theorems.hex_4a.hex_00.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_s841
import Theorems.hex_ca.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s841
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841
import Theorems.hex_50.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_8b.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s841
import Theorems.hex_7f.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_5b.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_s841
import Theorems.hex_7a.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Pack
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Farkas certificates by Kronecker packing

We want to derive a real linear inequality from a finite family of
inequalities (or equalities), by linear combination. Write everything
as nonnegativity (or positivity) conditions on linear expressions.
It remains to show that some *linear expression* evaluates to zero.
We'll do this by Kronecker packing: substitute powers of a sufficiently
large natural number and compute.

* `Slots`: an environment of real variables, annotated by the
  corresponding powers of the base.
* `Word e x k`: in environment e there's a not-too-big linear form
  evaluating to x, whose Kronecker encoding is congruent to k
  modulo the *next* power ("cap"). Think of k as produced by a
  signed evaluation with a positive bias — each occurrence of a
  variable or its negation contributes at least cap. Thus k also
  bounds coefficient sizes.
* `Pass e k s`: a valid nonnegativity assertion (strict if s) about a word
  of score k.
* Certificate theorems in `Pack`, building from slots to words to
  nonnegativity to conclusion. Numeric index is a **single** natural,
  usually computed by an addition. Score expressions are built symbolically and only reduced
  at the final check.
* Meta API: `Farkas.emit`.

Proof heart of this module: `digits`, that coefficients less than
the base in absolute value can't give a zero below the next power
without all vanishing (hence evaluation at the variables is zero too).
Applied for decoding as follows. Our word vouches that score k
is congruent to the Kronecker encoding z modulo the next power c,
and that each coefficient has modulus ≤ k / c. If the score is a
multiple of c less than c times the base, then z is also a multiple
of c; by `digits`, the latter forces zero, as desired.

At the meta level we expect to hit these decoding conditions because:
the score is computed on syntax (distribute signs through, turn each
signed variable of weight d into 2*c ± d, and apply nonnegative scalings
and addition). Thus if there's exact linear cancellation, we expect
score exactly 2*c times the "mass" (total absolute weight of all
occurrences, before any cancellation); set base larger than twice the mass.

Part of the `scl` tactic; may also be useful independently.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

namespace Pack
open RealTerm

variable {b c : Nat}

section
variable (e : Env)

theorem negM (x : ℝ) (k : Nat) (h : Word e x k) :
    Word e (RealTerm.neg (RealTerm.neg x)) k := by simpa

end

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

theorem compareEq (b : Bool) (x y : ℝ) (e : x = y) : L b x = L b y := e ▸ rfl

local prefix:75 "-ₗ " => RealTerm.neg

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem inv_rules (b : Bool) (x : ℝ) :
    L b (x⁻¹) = -ₗ L b x ∧
    (0 < x → 0 < x⁻¹) ∧ (x < 0 → x⁻¹ < 0) ∧
    (0 ≤ x → 0 ≤ x⁻¹) ∧ (x ≤ 0 → x⁻¹ ≤ 0) := by
  exact ⟨by simp [L_eq, RealTerm.neg, neg_div], inv_pos.mpr, inv_neg''.mpr,
    inv_nonneg.mpr, inv_nonpos.mpr⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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
theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

theorem dist (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) (h : x = y) : a = b := by rw [← e, h, f]

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search backend for `scl`

Input: guarded linear equalities and inequalities among real
quantities. Guards are also linear inequalities on those quantities.
Goal: derive a contradiction. We also add rules dynamically based on
the meaning of quantities (e.g., one is the log of another).

Algorithm overview:

* DPLL-style search, with a heuristic preference for saturating
  (finding consequences *without* case-splitting).
  The procedure is incomplete; it may not find the right cuts or
  may run out of resources.
* All the actual logical steps build (lazy) proofs. At a node, we want
  to prove False assuming all current branch literals. A new assumption
  may already give a conflict; there are also other possibilities, e.g.,
  no immediate effect, or triggering a wave of new inferences.
* `State.lp`: linear relaxation. We push unconditional facts (within
  the current branch) into the simplex engine; not the guarded clauses.
  We can check feasibility and get conflict proofs or a satisfying model
  (rational assignment). In particular this suffices for all the linear
  reasoning when there's no other structure.
* `infer`: exploit a rule for a new linear fact, forward when the guards
  are known, or backward when we can prove the negation of the conclusion
  and all guards but one. This uses an oracle (`prove?`: lookup, bounds,
  optionally LP entailment). Assertions to LP are implied by our problem
  and branch literals — *not* necessarily LP consequences of previous
  assertions.
* `State.known` / bounds: knowledge that should also hold in every model
  of the linear relaxation. We try to keep many guards resolved there
  because it's easier on the search. Much cheaper than making an LP query
  per guard, and more useful than just waiting for the model to suggest
  a cut on that guard. Interval propagation (`Bounds` below) is a
  workhorse.
* `Aliases`: direct equalities, also deriving equalities between
  logarithms by congruence.
* `lift`: when asserting a simple inequality, add a rule to lift it
  to logs (on the positive side). New assertions may in turn be lifted.
  E.g., an inequality on products of positives turns into an inequality
  on sums of logs; simplifying and lifting again might turn it into an
  inequality between logs-of-logs.
* `level`:
  1. Saturation loop (`State.step`) on interval bounds and deterministic
     rule propagation (watches for variables whose intervals/signs have
     changed). This doesn't call LP, so is fast and often incomplete.
  2. LP feasibility check. Try more deterministic inference (`eager`
     plugin and low-priority rules).
  3. The current model looks good so far. Find violated rules
     (`RuleViolated`) and run plugin producing suggested cuts by
     additional rules. Attempt deterministic propagation (`infer`)
     using LP queries as well, on a few high-priority cuts. Any new
     fact from such a propagation will cut off the model.
  4. Still stuck? Propose a case split on an unproved guard.
* `solve`: split and recurse if necessary. Conflict proofs come back
  with dependency information. If a branch wasn't used, we can prune.

Search parameters such as priorities and budget charges are heuristics
tuned to inequality problems from the project. Rank field on facts/rules:

* 0: primary; important also to lift. Through 3: used for cut generation,
  e.g., consider cancellations after lifting.
* 10: less useful for cuts; watch heuristic puts less emphasis on
  backward propagation.
* ≥100: don't watch.
* 200: flag to try after saturation (stored in `State.weak`).

The guardrails against excessive resource use are also heuristics.
-/

/-!
# Interval propagation

A fast but incomplete consequence procedure for the linear part.
We have hundreds of terms, and would like to know not just a feasible
assignment but the implied signs, to enable guarded rules. We propagate
explicit bounds on single variables (relative to our unit variable);
these are less sensitive to the choice of simplex basis.

This is a *finite* saturation: we limit the number of changes to
each endpoint. Sign improvements are prioritized.
-/

/-!
# Sparse echelon normal form

Used heuristically to select pairs of terms to relate, particularly
when they only come together after cancellation.
-/


/-!
# Search

A small search engine combining sparse linear real arithmetic with
guards and dynamic cut generation. All "known" facts carry proofs,
possibly depending on current case-split hypotheses.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

theorem eqFlip (x y : ℝ) (e : x = y) : y = x := e.symm
theorem eqComp (x y z : ℝ) (e : x = y) (f : y = z) : x = z := e.trans f

end OAI.NumberTheory.Transcendence.Arith.Scl
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

/-- Like `id`. Keeps the event input syntactically in the returned proof term
(e.g. for metavariable collection). -/
theorem here {p : α → Prop} (_ : l.Eventually p) (i : α) (h : p i) : p i :=
  h

end

end Internal


end

end OAI.NumberTheory.Transcendence.Shared.GenericPoint
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar bookkeeping for LoopD

Uses the shared `scl` tactic to verify the rather generous scale choices.
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction MixedTate.Kalman Filter

namespace Engine

private theorem ec53842_1252_1_429 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec53842_1252_1_278 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec53842_1252_1_278

private theorem ec53842_1252_1_568 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_1252_1_513 n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_1252_1_513) n) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec53842_1252_1_513

private theorem ec53842_1252_1_1335 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE ec53842_1252_1_886 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_1252_1_886

private theorem ec53842_1252_1_6533 :
    ∀ (c : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec53842_1252_1_6461 c) → @LE.le Real Real.instLE y (ec53842_1252_1_6461 c) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec53842_1252_1_6461 c)

private theorem ec53842_1252_1_6537 :
    ∀ (c : Nat), @LE.le Real Real.instLE (ec53842_1252_1_6461 c) (ec53842_1252_1_6461 c) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec53842_1252_1_6461 c)

private theorem ec53842_1252_1_6539 :
    ∀ (c : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec53842_1252_1_6461 c) → @LE.le Real Real.instLE x (ec53842_1252_1_6461 c) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec53842_1252_1_6461 c)

private theorem ec53842_1252_1_6548 :
    ∀ (c n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_6461 c) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_6461 c) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec53842_1252_1_6461 c)

private theorem ec53842_1252_1_6569 :
    ∀ (c : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec53842_1252_1_6461 c) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec53842_1252_1_6461 c)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec53842_1252_1_6461 c)) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec53842_1252_1_6461 c) (nat_lit 1048576)

private theorem ec53842_1252_1_6584 :
    ∀ (c n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_6461 c) n x → @LT.lt Real Real.instLT (ec53842_1252_1_6461 c) x :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec53842_1252_1_6461 c)

private theorem ec53842_1252_1_10085 :
    ∀ (c : Nat), @LE.le Real Real.instLE (ec53842_1252_1_4147 c) (ec53842_1252_1_6461 c) :=
  fun (c : Nat) ↦ ec53842_1252_1_6533 c ec53842_1252_1_3781 (ec53842_1252_1_4147 c) (ec53842_1252_1_6537 c)

private theorem ec53842_1252_1_11045 :
    ∀ (c : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec53842_1252_1_614 c)) (ec53842_1252_1_6461 c) :=
  fun (c : Nat) ↦ (ec53842_1252_1_6569 c (ec53842_1252_1_614 c) (ec53842_1252_1_6539 c (ec53842_1252_1_988 c) ec53842_1252_1_3276 (ec53842_1252_1_10085 c))).1

private theorem ec53842_1252_1_11736 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_1252_1_457)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_1252_1_457) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_1252_1_457

private theorem ec53842_1252_1_11738 :
    ∀ (s n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (@LT.lt Real Real.instLT (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11739 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5267 c) (ec53842_1252_1_5677 c)) ec53842_1252_1_9202) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c)) ec53842_1252_1_9202)) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 ec53842_1252_1_5371 ec53842_1252_1_5850) ec53842_1252_1_7666) (ec53842_1252_1_10674 ι ec_h0 c))) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_10674 ι ec_h0 c) ec53842_1252_1_2204) ec53842_1252_1_4230)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ genericMarker.1.2.1.2

private theorem ec53842_1252_1_11797 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5267 c) (ec53842_1252_1_5677 c)) ec53842_1252_1_9202) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c)) ec53842_1252_1_9202)) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 ec53842_1252_1_5371 ec53842_1252_1_5850) ec53842_1252_1_7666) (ec53842_1252_1_10674 ι ec_h0 c))) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11739 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11831 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5267 c) (ec53842_1252_1_5677 c)) ec53842_1252_1_9202) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c)) ec53842_1252_1_9202)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11797 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11851 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_1252_1_513 (ec53842_1252_1_11723 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_1252_1_513) (ec53842_1252_1_11723 s)) :=
  fun (s : Nat) ↦ ec53842_1252_1_568 (ec53842_1252_1_11723 s)

private theorem ec53842_1252_1_11915 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_1252_1_513 (ec53842_1252_1_11765 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_1252_1_513) (ec53842_1252_1_11765 s)) :=
  fun (s : Nat) ↦ ec53842_1252_1_568 (ec53842_1252_1_11765 s)

private theorem ec53842_1252_1_11919 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11926 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11723 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11723 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11723 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11723 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11723 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE ec53842_1252_1_886 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11723 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11723 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_1335 (ec53842_1252_1_11723 s)).2

private theorem ec53842_1252_1_11931 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11765 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11765 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE ec53842_1252_1_886 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11765 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_1335 (ec53842_1252_1_11765 s)).2

private theorem ec53842_1252_1_11933 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c)) ec53842_1252_1_9202) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11831 ι ec_h0 C c S k genericMarker).2

private theorem ec53842_1252_1_11974 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_1252_1_11827 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_11827 s)

private theorem ec53842_1252_1_11996 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11868 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11868 s))) (ec53842_1252_1_11868 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_11868 s)

private theorem ec53842_1252_1_12014 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11881 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11881 s))) (ec53842_1252_1_11881 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_11881 s)

private theorem ec53842_1252_1_12030 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_11827 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_11827 s)

private theorem ec53842_1252_1_12047 :
    ∀ (s : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) a) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) c) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_1252_1_11827 s)

private theorem ec53842_1252_1_12054 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11868 s))) (ec53842_1252_1_11868 s) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11996 s).2

private theorem ec53842_1252_1_12061 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11765 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11931 s).2.1

private theorem ec53842_1252_1_12064 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11881 s))) (ec53842_1252_1_11881 s) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12014 s).2

private theorem ec53842_1252_1_12067 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11723 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11723 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11926 s).2.1

private theorem ec53842_1252_1_12073 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_12025 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_12025 s)

private theorem ec53842_1252_1_12094 :
    ∀ (s : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) c) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_1252_1_12025 s)

private theorem ec53842_1252_1_12115 :
    ∀ (s : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) a) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) c) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_1252_1_12025 s)

private theorem ec53842_1252_1_12218 :
    ∀ (s : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_576 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) ec53842_1252_1_576) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) c) :=
  fun (s : Nat) ↦ ec53842_1252_1_12047 s ec53842_1252_1_576

private theorem ec53842_1252_1_12231 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_456) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11738 s ec53842_1252_1_456 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 45))).1

private theorem ec53842_1252_1_12244 :
    ∀ (s : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_1252_1_12032 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12032 s)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12032 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_12032 s))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12032 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec53842_1252_1_12032 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12032 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_12032 s))) (@LE.le Real Real.instLE (ec53842_1252_1_12032 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec53842_1252_1_12032 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec53842_1252_1_12032 s)

private theorem ec53842_1252_1_12290 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec53842_1252_1_12185 s)) (ec53842_1252_1_12185 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_12185 s)

private theorem ec53842_1252_1_12321 :
    ∀ (s : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11962 s)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11962 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11962 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11962 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (@LE.le Real Real.instLE (ec53842_1252_1_11962 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec53842_1252_1_11962 s)

private theorem ec53842_1252_1_12340 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11962 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12321 s).1

private theorem ec53842_1252_1_12341 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_1252_1_12032 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12032 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12244 s).1

private theorem ec53842_1252_1_12384 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_1252_1_12322 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_12322 s)

private theorem ec53842_1252_1_12450 :
    ∀ (s : Nat) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) b → @Eq Real x y → @Eq Real a b :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_12322 s)

private theorem ec53842_1252_1_12461 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_12322 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_12322 s)

private theorem ec53842_1252_1_12570 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_456)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_456 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11919 s ec53842_1252_1_456 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec53842_1252_1_12647 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12496 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec53842_1252_1_12496 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_12496 s)

private theorem ec53842_1252_1_12663 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec53842_1252_1_12496 s)) (ec53842_1252_1_12496 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_12496 s)

private theorem ec53842_1252_1_13000 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11881 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11881 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_11881 s)).2.1 (ec53842_1252_1_12231 s)

private theorem ec53842_1252_1_13163 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11948 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11902 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_11948 s) (ec53842_1252_1_11902 s) (ec53842_1252_1_11851 s)

private theorem ec53842_1252_1_13232 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ec53842_1252_1_6653 c (ec53842_1252_1_239 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ @id (ec53842_1252_1_6653 c (ec53842_1252_1_239 k)) (@ec53842_1252_1_429 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c) k (ec53842_1252_1_11933 ι ec_h0 C c S k genericMarker).1)

private theorem ec53842_1252_1_13513 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_6461 c) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_6548 c (nat_lit 2) (ec53842_1252_1_239 k) (ec53842_1252_1_13232 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13679 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) ec53842_1252_1_576) (ec53842_1252_1_12185 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12185 s)) :=
  fun (s : Nat) ↦ ec53842_1252_1_12218 s (ec53842_1252_1_12185 s) (ec53842_1252_1_12185 s) (ec53842_1252_1_12290 s)

private theorem ec53842_1252_1_13820 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (ec53842_1252_1_6461 c) (ec53842_1252_1_11895 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_6584 c (nat_lit 2) (ec53842_1252_1_11895 k) (ec53842_1252_1_13513 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_14743 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_11827 s)) (ec53842_1252_1_12771 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_11974 s (ec53842_1252_1_11827 s) (ec53842_1252_1_12185 s) (ec53842_1252_1_12185 s) (ec53842_1252_1_12771 s) (ec53842_1252_1_12030 s) (ec53842_1252_1_12030 s) (ec53842_1252_1_13679 s)

private theorem ec53842_1252_1_19872 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec53842_1252_1_533 p) (ec53842_1252_1_11713 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_533 p)) (ec53842_1252_1_11713 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_1252_1_533 p) (ec53842_1252_1_11713 s)

private theorem ec53842_1252_1_19935 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_19883 s p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19883 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_19883 s p)

private theorem ec53842_1252_1_19950 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19737 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11713 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19737 p)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11713 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19737 p) → @LE.le Real Real.instLE (ec53842_1252_1_19737 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11713 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s)).2

private theorem ec53842_1252_1_19959 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (ec53842_1252_1_6461 c) (ec53842_1252_1_11895 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_13820 ι ec_h0 C c S k genericMarker

private theorem ec53842_1252_1_19983 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec53842_1252_1_19813 s p) (ec53842_1252_1_12160 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_19813 s p)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12160 s))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53842_1252_1_19813 s p) (ec53842_1252_1_12160 s)

private theorem ec53842_1252_1_20014 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11713 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19737 p))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_1252_1_19950 s p).2.1

private theorem ec53842_1252_1_20049 :
    ∀ (s : Nat) (p : Nat.Primes) (y a b c : Real), @Eq Real (ec53842_1252_1_20025 s p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20025 s p) y) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_20025 s p)

private theorem ec53842_1252_1_20058 :
    ∀ (s : Nat) (p : Nat.Primes) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20025 s p) a) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20025 s p) c) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_1252_1_20025 s p)

private theorem ec53842_1252_1_20064 :
    ∀ (s : Nat) (p : Nat.Primes) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20025 s p) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20025 s p) c) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_1252_1_20025 s p)

private theorem ec53842_1252_1_20080 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_20025 s p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20025 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_20025 s p)

private theorem ec53842_1252_1_20110 :
    ∀ (s : Nat) (p : Nat.Primes) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_576 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20025 s p) ec53842_1252_1_576) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20025 s p) c) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20058 s p ec53842_1252_1_576

private theorem ec53842_1252_1_20135 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_20102 s p) (ec53842_1252_1_20102 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_20102 s p)

private theorem ec53842_1252_1_20138 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20088 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec53842_1252_1_20088 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_20088 s p)

private theorem ec53842_1252_1_20169 :
    ∀ (s : Nat) (p : Nat.Primes) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20088 s p) b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20088 s p)) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) c) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12115 s (ec53842_1252_1_20088 s p)

private theorem ec53842_1252_1_20175 :
    ∀ (s : Nat) (p : Nat.Primes) (y a b c : Real), @Eq Real (ec53842_1252_1_20159 s p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20159 s p) y) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_20159 s p)

private theorem ec53842_1252_1_20177 :
    ∀ (s : Nat) (p : Nat.Primes) (y a b c : Real), @Eq Real (ec53842_1252_1_20129 s p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20129 s p) y) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_20129 s p)

private theorem ec53842_1252_1_20210 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12496 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19883 s p) ec53842_1252_1_576)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19883 s p) (ec53842_1252_1_12496 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_1252_1_19883 s p) (ec53842_1252_1_12496 s) ec53842_1252_1_576 (ec53842_1252_1_12496 s) (ec53842_1252_1_12647 s)

private theorem ec53842_1252_1_20224 :
    ∀ (s : Nat) (p : Nat.Primes) (a b c : Real), @Eq Real (ec53842_1252_1_20159 s p) a → @Eq Real (ec53842_1252_1_11827 s) b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20159 s p) (ec53842_1252_1_11827 s)) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20175 s p (ec53842_1252_1_11827 s)

private theorem ec53842_1252_1_20231 :
    ∀ (s : Nat) (p : Nat.Primes) (c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20088 s p) (ec53842_1252_1_12185 s)) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20088 s p)) (ec53842_1252_1_12185 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) c) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20169 s p (ec53842_1252_1_12185 s)

private theorem ec53842_1252_1_20236 :
    ∀ (s : Nat) (p : Nat.Primes) (a b c : Real), @Eq Real (ec53842_1252_1_20159 s p) a → @Eq Real (ec53842_1252_1_12025 s) b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20159 s p) (ec53842_1252_1_12025 s)) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20175 s p (ec53842_1252_1_12025 s)

private theorem ec53842_1252_1_20254 :
    ∀ (s : Nat) (p : Nat.Primes) (y : Real), @Eq Real (ec53842_1252_1_20244 s p) y → @Eq Real y (ec53842_1252_1_20244 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_1252_1_20244 s p)

private theorem ec53842_1252_1_20264 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_20244 s p) (ec53842_1252_1_20244 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_20244 s p)

private theorem ec53842_1252_1_20267 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_20240 s p) (ec53842_1252_1_20240 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_20240 s p)

private theorem ec53842_1252_1_20269 :
    ∀ (s : Nat) (p : Nat.Primes) (y : Real), @Eq Real (ec53842_1252_1_20240 s p) y → @Eq Real y (ec53842_1252_1_20240 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_1252_1_20240 s p)

private theorem ec53842_1252_1_20275 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20025 s p) ec53842_1252_1_576) (ec53842_1252_1_12185 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20025 s p) (ec53842_1252_1_12185 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20110 s p (ec53842_1252_1_12185 s) (ec53842_1252_1_12185 s) (ec53842_1252_1_12290 s)

private theorem ec53842_1252_1_20279 :
    ∀ (s : Nat) (p : Nat.Primes) (a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20129 s p) (ec53842_1252_1_12025 s)) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20129 s p) (ec53842_1252_1_11827 s)) b → @Eq Real (ec53842_1252_1_12025 s) (ec53842_1252_1_11827 s) → @Eq Real a b :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_20129 s p) (ec53842_1252_1_12025 s) (ec53842_1252_1_11827 s)

private theorem ec53842_1252_1_20417 :
    ∀ (s : Nat) (p : Nat.Primes) (c : Real), @Eq Real (ec53842_1252_1_12508 s) (ec53842_1252_1_12771 s) → @Eq Real (ec53842_1252_1_20025 s p) (ec53842_1252_1_20088 s p) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12771 s) (ec53842_1252_1_20088 s p)) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20025 s p)) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_12508 s) (ec53842_1252_1_20025 s p) (ec53842_1252_1_12771 s) (ec53842_1252_1_20088 s p)

private theorem ec53842_1252_1_20421 :
    ∀ (s : Nat) (p : Nat.Primes) (c : Real), @Eq Real (ec53842_1252_1_20025 s p) (ec53842_1252_1_20088 s p) → @Eq Real (ec53842_1252_1_11827 s) (ec53842_1252_1_12185 s) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20088 s p) (ec53842_1252_1_12185 s)) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20025 s p) (ec53842_1252_1_11827 s)) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20049 s p (ec53842_1252_1_11827 s) (ec53842_1252_1_20088 s p) (ec53842_1252_1_12185 s)

private theorem ec53842_1252_1_20423 :
    ∀ (s : Nat) (p : Nat.Primes) (c : Real), @Eq Real (ec53842_1252_1_20025 s p) (ec53842_1252_1_20088 s p) → @Eq Real (ec53842_1252_1_12025 s) (ec53842_1252_1_12329 s) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20088 s p) (ec53842_1252_1_12329 s)) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20025 s p) (ec53842_1252_1_12025 s)) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20049 s p (ec53842_1252_1_12025 s) (ec53842_1252_1_20088 s p) (ec53842_1252_1_12329 s)

private theorem ec53842_1252_1_20456 :
    ∀ (s : Nat) (p : Nat.Primes) (z : Real), @Eq Real (ec53842_1252_1_12683 s (ec53842_1252_1_20025 s p)) z → @Eq Real (ec53842_1252_1_20244 s p) z → @Eq Real (ec53842_1252_1_12683 s (ec53842_1252_1_20025 s p)) (ec53842_1252_1_20244 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_12683 s (ec53842_1252_1_20025 s p)) (ec53842_1252_1_20244 s p)

private theorem ec53842_1252_1_20500 :
    ∀ (s : Nat) (p : Nat.Primes) (c : Real), @Eq Real (ec53842_1252_1_20129 s p) (ec53842_1252_1_20189 s p) → @Eq Real (ec53842_1252_1_11827 s) (ec53842_1252_1_12185 s) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20189 s p) (ec53842_1252_1_12185 s)) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20129 s p) (ec53842_1252_1_11827 s)) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20177 s p (ec53842_1252_1_11827 s) (ec53842_1252_1_20189 s p) (ec53842_1252_1_12185 s)

private theorem ec53842_1252_1_20515 :
    ∀ (s : Nat) (p : Nat.Primes) (z : Real), @Eq Real (ec53842_1252_1_20178 s p (ec53842_1252_1_12025 s)) z → @Eq Real (ec53842_1252_1_20240 s p) z → @Eq Real (ec53842_1252_1_20178 s p (ec53842_1252_1_12025 s)) (ec53842_1252_1_20240 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_20178 s p (ec53842_1252_1_12025 s)) (ec53842_1252_1_20240 s p)

private theorem ec53842_1252_1_20563 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20088 s p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) ec53842_1252_1_576)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20088 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12094 s (ec53842_1252_1_20088 s p) ec53842_1252_1_576 (ec53842_1252_1_20088 s p) (ec53842_1252_1_20138 s p)

private theorem ec53842_1252_1_20611 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20025 s p)) (ec53842_1252_1_20244 s p) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20028 s p)) (ec53842_1252_1_20102 s p) → @Eq Real (ec53842_1252_1_20025 s p) (ec53842_1252_1_20028 s p) → @Eq Real (ec53842_1252_1_20244 s p) (ec53842_1252_1_20102 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_12508 s) (ec53842_1252_1_20025 s p) (ec53842_1252_1_20028 s p) (ec53842_1252_1_20244 s p) (ec53842_1252_1_20102 s p)

private theorem ec53842_1252_1_20613 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20159 s p) (ec53842_1252_1_12025 s)) (ec53842_1252_1_20240 s p) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20159 s p) (ec53842_1252_1_11827 s)) (ec53842_1252_1_20244 s p) → @Eq Real (ec53842_1252_1_12025 s) (ec53842_1252_1_11827 s) → @Eq Real (ec53842_1252_1_20240 s p) (ec53842_1252_1_20244 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_20159 s p) (ec53842_1252_1_12025 s) (ec53842_1252_1_11827 s) (ec53842_1252_1_20240 s p) (ec53842_1252_1_20244 s p)

private theorem ec53842_1252_1_20631 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19883 s p) (ec53842_1252_1_12322 s)) (ec53842_1252_1_20040 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_19883 s p) (ec53842_1252_1_12322 s) (ec53842_1252_1_19978 s p) (ec53842_1252_1_12496 s) (ec53842_1252_1_20040 s p) (ec53842_1252_1_19935 s p) (ec53842_1252_1_12461 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_1252_1_19883 s p) ec53842_1252_1_576 (ec53842_1252_1_12496 s) (ec53842_1252_1_12496 s) (ec53842_1252_1_12663 s))

private theorem ec53842_1252_1_20717 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20025 s p) (ec53842_1252_1_11827 s)) (ec53842_1252_1_20144 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20421 s p (ec53842_1252_1_20144 s p) (ec53842_1252_1_20080 s p) (ec53842_1252_1_12030 s) (ec53842_1252_1_20275 s p)

private theorem ec53842_1252_1_20857 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20025 s p) (ec53842_1252_1_12025 s)) (ec53842_1252_1_20189 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20423 s p (ec53842_1252_1_20189 s p) (ec53842_1252_1_20080 s p) (ec53842_1252_1_12073 s) (ec53842_1252_1_20563 s p)

private theorem ec53842_1252_1_21264 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_20028 s p) (ec53842_1252_1_19999 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12450 s (ec53842_1252_1_19883 s p) (ec53842_1252_1_19911 s p) (ec53842_1252_1_20028 s p) (ec53842_1252_1_19999 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_12445 s (ec53842_1252_1_19883 s p)) (ec53842_1252_1_20028 s p) (ec53842_1252_1_20040 s p) (ec53842_1252_1_12384 s (ec53842_1252_1_19883 s p) (ec53842_1252_1_12496 s) (ec53842_1252_1_19978 s p) (ec53842_1252_1_20040 s p) (ec53842_1252_1_12461 s) (ec53842_1252_1_19935 s p) (ec53842_1252_1_20210 s p)) (ec53842_1252_1_20631 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_19999 s p)) (ec53842_1252_1_19872 s p)

private theorem ec53842_1252_1_21318 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20028 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19999 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_20028 s p) (ec53842_1252_1_19999 s p) (ec53842_1252_1_21264 s p)

private theorem ec53842_1252_1_21391 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)

private theorem ec53842_1252_1_21393 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) d t :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)

private theorem ec53842_1252_1_21395 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)

private theorem ec53842_1252_1_21398 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1951035452224365405039452209157621699911154500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1951035452224365405039452209157621699911154500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1951035452224365405039452209157621699911154500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7083 d) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)

private theorem ec53842_1252_1_21404 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21407 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21411 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21413 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21416 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21417 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add k_1 l) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21418 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21419 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21421 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21424 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_576 ec53842_1252_1_7195 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_7195) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21418 c k s p B ec53842_1252_1_576 ec53842_1252_1_7195

private theorem ec53842_1252_1_21530 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_6893 (ec53842_1252_1_21385 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_6893 (ec53842_1252_1_12135 s) (ec53842_1252_1_21385 c k s p B) (ec53842_1252_1_21391 c k s p B)

private theorem ec53842_1252_1_21531 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_12135 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_6893) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_6893 (ec53842_1252_1_12135 s) (ec53842_1252_1_21385 c k s p B) (ec53842_1252_1_21391 c k s p B)

private theorem ec53842_1252_1_21604 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_6851 (ec53842_1252_1_21383 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_6851 (ec53842_1252_1_12743 s) (ec53842_1252_1_21383 c k s p B) (ec53842_1252_1_21530 c k s p B)

private theorem ec53842_1252_1_21683 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_6696 (ec53842_1252_1_21379 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_6696 (ec53842_1252_1_12166 s) (ec53842_1252_1_21379 c k s p B) (ec53842_1252_1_21604 c k s p B)

private theorem ec53842_1252_1_21740 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_6599 (ec53842_1252_1_21373 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_6599 (ec53842_1252_1_20183 s p) (ec53842_1252_1_21373 c k s p B) (ec53842_1252_1_21683 c k s p B)

private theorem ec53842_1252_1_21788 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_6454 (ec53842_1252_1_21371 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_6454 (ec53842_1252_1_12281 s) (ec53842_1252_1_21371 c k s p B) (ec53842_1252_1_21740 c k s p B)

private theorem ec53842_1252_1_21836 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_6381 (ec53842_1252_1_21369 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_6381 (ec53842_1252_1_12342 s) (ec53842_1252_1_21369 c k s p B) (ec53842_1252_1_21788 c k s p B)

private theorem ec53842_1252_1_21883 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_6220 (ec53842_1252_1_21366 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_6220 (ec53842_1252_1_19956 s B) (ec53842_1252_1_21366 c k s p B) (ec53842_1252_1_21836 c k s p B)

private theorem ec53842_1252_1_21923 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_6092 (ec53842_1252_1_21364 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_6092 (ec53842_1252_1_12120 s) (ec53842_1252_1_21364 c k s p B) (ec53842_1252_1_21883 c k s p B)

private theorem ec53842_1252_1_21953 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_5915 (ec53842_1252_1_21362 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_5915 (ec53842_1252_1_11878 s) (ec53842_1252_1_21362 c k s p B) (ec53842_1252_1_21923 c k s p B)

private theorem ec53842_1252_1_21974 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_5841 (ec53842_1252_1_21355 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_5841 (ec53842_1252_1_20061 s p) (ec53842_1252_1_21355 c k s p B) (ec53842_1252_1_21953 c k s p B)

private theorem ec53842_1252_1_21992 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_5692 (ec53842_1252_1_21349 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_5692 (ec53842_1252_1_20294 s p) (ec53842_1252_1_21349 c k s p B) (ec53842_1252_1_21974 c k s p B)

private theorem ec53842_1252_1_22004 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_11881 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_5489) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_5489 (ec53842_1252_1_11881 s) (ec53842_1252_1_21347 c k s p B) (ec53842_1252_1_21992 c k s p B)

private theorem ec53842_1252_1_22005 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_5489 (ec53842_1252_1_21347 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_5489 (ec53842_1252_1_11881 s) (ec53842_1252_1_21347 c k s p B) (ec53842_1252_1_21992 c k s p B)

private theorem ec53842_1252_1_22013 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_5442 (ec53842_1252_1_21343 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_5442 (ec53842_1252_1_20054 s B) (ec53842_1252_1_21343 c k s p B) (ec53842_1252_1_22005 c k s p B)

private theorem ec53842_1252_1_22017 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_5282 (ec53842_1252_1_21326 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_5282 (ec53842_1252_1_614 c) (ec53842_1252_1_21326 c k s p B) (ec53842_1252_1_22013 c k s p B)

private theorem ec53842_1252_1_22023 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_5125 (ec53842_1252_1_21322 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_5125 (ec53842_1252_1_11914 s) (ec53842_1252_1_21322 c k s p B) (ec53842_1252_1_22017 c k s p B)

private theorem ec53842_1252_1_22027 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_4988 (ec53842_1252_1_21315 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_4988 (ec53842_1252_1_12278 s) (ec53842_1252_1_21315 c k s p B) (ec53842_1252_1_22023 c k s p B)

private theorem ec53842_1252_1_22040 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_11838 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7083 ec53842_1252_1_4814) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21398 c k s p B ec53842_1252_1_4814 (ec53842_1252_1_11838 s) (ec53842_1252_1_21297 c k s p B) (ec53842_1252_1_22027 c k s p B)

private theorem ec53842_1252_1_22041 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_4814 (ec53842_1252_1_21297 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_4814 (ec53842_1252_1_11838 s) (ec53842_1252_1_21297 c k s p B) (ec53842_1252_1_22027 c k s p B)

private theorem ec53842_1252_1_22046 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_20294 s p) (ec53842_1252_1_20183 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8998 ec53842_1252_1_9292) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21419 c k s p B (ec53842_1252_1_20294 s p) (ec53842_1252_1_20183 s p) ec53842_1252_1_8998 ec53842_1252_1_9292 (ec53842_1252_1_21398 c k s p B ec53842_1252_1_5692 (ec53842_1252_1_20294 s p) (ec53842_1252_1_21349 c k s p B) (ec53842_1252_1_21974 c k s p B)) (ec53842_1252_1_21395 c k s p B ec53842_1252_1_6599 (ec53842_1252_1_20183 s p) (ec53842_1252_1_21373 c k s p B) (ec53842_1252_1_21683 c k s p B))

private theorem ec53842_1252_1_22055 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (ec53842_1252_1_12419 s) ec53842_1252_1_8212 → @Eq Real (ec53842_1252_1_12419 s) (ec53842_1252_1_12370 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8767 ec53842_1252_1_8212) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21413 c k s p B (ec53842_1252_1_12370 s) (ec53842_1252_1_12419 s) ec53842_1252_1_8767 ec53842_1252_1_8212 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_1252_1_21397 c k s p B) (ec53842_1252_1_12278 s) ec53842_1252_1_8767 (ec53842_1252_1_21395 c k s p B ec53842_1252_1_4988 (ec53842_1252_1_12278 s) (ec53842_1252_1_21315 c k s p B) (ec53842_1252_1_22023 c k s p B)))

private theorem ec53842_1252_1_22074 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (ec53842_1252_1_11914 s) ec53842_1252_1_8821 → @Eq Real (ec53842_1252_1_11838 s) (ec53842_1252_1_11914 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8709 ec53842_1252_1_8821) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21419 c k s p B (ec53842_1252_1_11838 s) (ec53842_1252_1_11914 s) ec53842_1252_1_8709 ec53842_1252_1_8821 (ec53842_1252_1_22040 c k s p B)

private theorem ec53842_1252_1_22099 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_4620 (ec53842_1252_1_21276 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_4620 (ec53842_1252_1_12219 s) (ec53842_1252_1_21276 c k s p B) (ec53842_1252_1_22041 c k s p B)

private theorem ec53842_1252_1_22101 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_12219 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_4620) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_4620 (ec53842_1252_1_12219 s) (ec53842_1252_1_21276 c k s p B) (ec53842_1252_1_22041 c k s p B)

private theorem ec53842_1252_1_22162 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8998 ec53842_1252_1_9292) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22046 c k s p B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_20240 s p) (ec53842_1252_1_20102 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec53842_1252_1_20240 s p) (ec53842_1252_1_20244 s p) (ec53842_1252_1_20102 s p) (ec53842_1252_1_20254 s p (ec53842_1252_1_20240 s p) (ec53842_1252_1_20269 s p (ec53842_1252_1_20244 s p) (ec53842_1252_1_20613 s p (ec53842_1252_1_20515 s p (ec53842_1252_1_20205 s p) (ec53842_1252_1_20236 s p (ec53842_1252_1_20144 s p) (ec53842_1252_1_12329 s) (ec53842_1252_1_20205 s p) (ec53842_1252_1_20717 s p) (ec53842_1252_1_12073 s) (ec53842_1252_1_12094 s (ec53842_1252_1_20144 s p) ec53842_1252_1_576 (ec53842_1252_1_20144 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_20144 s p)))) (ec53842_1252_1_20500 s p (ec53842_1252_1_20205 s p) (ec53842_1252_1_20857 s p) (ec53842_1252_1_12030 s) (ec53842_1252_1_20231 s p (ec53842_1252_1_20144 s p) (ec53842_1252_1_20275 s p)))) (ec53842_1252_1_20264 s p) (ec53842_1252_1_11915 s)))) (ec53842_1252_1_20611 s p (ec53842_1252_1_20456 s p (ec53842_1252_1_20147 s p) (ec53842_1252_1_20417 s p (ec53842_1252_1_20147 s p) (ec53842_1252_1_14743 s) (ec53842_1252_1_20080 s p) (ec53842_1252_1_20064 s p (ec53842_1252_1_12771 s) ec53842_1252_1_576 (ec53842_1252_1_12771 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_12771 s)))) (ec53842_1252_1_20224 s p (ec53842_1252_1_20144 s p) (ec53842_1252_1_12185 s) (ec53842_1252_1_20147 s p) (ec53842_1252_1_20717 s p) (ec53842_1252_1_12030 s) (ec53842_1252_1_20058 s p (ec53842_1252_1_12185 s) (ec53842_1252_1_12185 s) (ec53842_1252_1_12771 s) (ec53842_1252_1_13679 s)))) (ec53842_1252_1_20135 s p) (ec53842_1252_1_19983 s p))))

private theorem ec53842_1252_1_22178 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_12080 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_4373) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_4373 (ec53842_1252_1_12080 s) (ec53842_1252_1_21270 c k s p B) (ec53842_1252_1_22099 c k s p B)

private theorem ec53842_1252_1_22179 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_4373 (ec53842_1252_1_21270 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_4373 (ec53842_1252_1_12080 s) (ec53842_1252_1_21270 c k s p B) (ec53842_1252_1_22099 c k s p B)

private theorem ec53842_1252_1_22180 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12080 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7083 ec53842_1252_1_4373) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21398 c k s p B ec53842_1252_1_4373 (ec53842_1252_1_12080 s) (ec53842_1252_1_21270 c k s p B) (ec53842_1252_1_22099 c k s p B)

private theorem ec53842_1252_1_22210 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 8191999)) ec53842_1252_1_10709) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_10709 Bool.false (nat_lit 8191999) (ec53842_1252_1_22162 c k s p B)

private theorem ec53842_1252_1_22225 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (ec53842_1252_1_12219 s) ec53842_1252_1_8650 → @Eq Real (ec53842_1252_1_12080 s) (ec53842_1252_1_12219 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8579 ec53842_1252_1_8650) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21419 c k s p B (ec53842_1252_1_12080 s) (ec53842_1252_1_12219 s) ec53842_1252_1_8579 ec53842_1252_1_8650 (ec53842_1252_1_22180 c k s p B)

private theorem ec53842_1252_1_22247 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_4293 (ec53842_1252_1_21206 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_4293 (ec53842_1252_1_20332 s p) (ec53842_1252_1_21206 c k s p B) (ec53842_1252_1_22179 c k s p B)

private theorem ec53842_1252_1_22258 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_11330 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10727 ec53842_1252_1_11330) (Bool.or Bool.false Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_10727 ec53842_1252_1_11330 Bool.false Bool.true (ec53842_1252_1_22210 c k s p B)

private theorem ec53842_1252_1_22262 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_12120 s) (ec53842_1252_1_12198 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9132 ec53842_1252_1_9139) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21413 c k s p B (ec53842_1252_1_12198 s) (ec53842_1252_1_12120 s) ec53842_1252_1_9132 ec53842_1252_1_9139 (ec53842_1252_1_21421 c k s p B (ec53842_1252_1_11878 s) ec53842_1252_1_9083 (nat_lit 90) (ec53842_1252_1_21398 c k s p B ec53842_1252_1_5915 (ec53842_1252_1_11878 s) (ec53842_1252_1_21362 c k s p B) (ec53842_1252_1_21923 c k s p B))) (ec53842_1252_1_21395 c k s p B ec53842_1252_1_6092 (ec53842_1252_1_12120 s) (ec53842_1252_1_21364 c k s p B) (ec53842_1252_1_21883 c k s p B))

private theorem ec53842_1252_1_22263 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9132 ec53842_1252_1_9139) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22262 c k s p B (ec53842_1252_1_12570 s)

private theorem ec53842_1252_1_22300 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 4482940834676735999)) ec53842_1252_1_10700) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_10700 Bool.false (nat_lit 4482940834676735999) (ec53842_1252_1_22263 c k s p B)

private theorem ec53842_1252_1_22309 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_4099 (ec53842_1252_1_21122 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_4099 (ec53842_1252_1_20150 c s B) (ec53842_1252_1_21122 c k s p B) (ec53842_1252_1_22247 c k s p B)

private theorem ec53842_1252_1_22360 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_3947 (ec53842_1252_1_20935 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_3947 (ec53842_1252_1_20493 c s p B) (ec53842_1252_1_20935 c k s p B) (ec53842_1252_1_22309 c k s p B)

private theorem ec53842_1252_1_22391 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_3758 (ec53842_1252_1_20851 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_3758 (ec53842_1252_1_20288 s p) (ec53842_1252_1_20851 c k s p B) (ec53842_1252_1_22360 c k s p B)

private theorem ec53842_1252_1_22392 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_20288 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7083 ec53842_1252_1_3758) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21398 c k s p B ec53842_1252_1_3758 (ec53842_1252_1_20288 s p) (ec53842_1252_1_20851 c k s p B) (ec53842_1252_1_22360 c k s p B)

private theorem ec53842_1252_1_22458 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (ec53842_1252_1_20294 s p) ec53842_1252_1_9017 → @Eq Real (ec53842_1252_1_20288 s p) (ec53842_1252_1_20294 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8321 ec53842_1252_1_9017) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21419 c k s p B (ec53842_1252_1_20288 s p) (ec53842_1252_1_20294 s p) ec53842_1252_1_8321 ec53842_1252_1_9017 (ec53842_1252_1_22392 c k s p B)

private theorem ec53842_1252_1_22464 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_3441 (ec53842_1252_1_20785 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_3441 (ec53842_1252_1_19923 s p) (ec53842_1252_1_20785 c k s p B) (ec53842_1252_1_22391 c k s p B)

private theorem ec53842_1252_1_22465 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_19923 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_3441) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_3441 (ec53842_1252_1_19923 s p) (ec53842_1252_1_20785 c k s p B) (ec53842_1252_1_22391 c k s p B)

private theorem ec53842_1252_1_22503 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_12419 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_3209) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_3209 (ec53842_1252_1_12419 s) (ec53842_1252_1_20749 c k s p B) (ec53842_1252_1_22464 c k s p B)

private theorem ec53842_1252_1_22504 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_3209 (ec53842_1252_1_20749 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_3209 (ec53842_1252_1_12419 s) (ec53842_1252_1_20749 c k s p B) (ec53842_1252_1_22464 c k s p B)

private theorem ec53842_1252_1_22540 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_19973 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7083 ec53842_1252_1_3052) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21398 c k s p B ec53842_1252_1_3052 (ec53842_1252_1_19973 s p) (ec53842_1252_1_20681 c k s p B) (ec53842_1252_1_22504 c k s p B)

private theorem ec53842_1252_1_22542 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_3052 (ec53842_1252_1_20681 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_3052 (ec53842_1252_1_19973 s p) (ec53842_1252_1_20681 c k s p B) (ec53842_1252_1_22504 c k s p B)

private theorem ec53842_1252_1_22572 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (ec53842_1252_1_19923 s p) ec53842_1252_1_8261 → @Eq Real (ec53842_1252_1_19973 s p) (ec53842_1252_1_19923 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8164 ec53842_1252_1_8261) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21419 c k s p B (ec53842_1252_1_19973 s p) (ec53842_1252_1_19923 s p) ec53842_1252_1_8164 ec53842_1252_1_8261 (ec53842_1252_1_22540 c k s p B)

private theorem ec53842_1252_1_22578 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_2897 (ec53842_1252_1_20643 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_2897 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20643 c k s p B) (ec53842_1252_1_22542 c k s p B)

private theorem ec53842_1252_1_22612 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_12281 s) (ec53842_1252_1_12080 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9239 ec53842_1252_1_8575) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21419 c k s p B (ec53842_1252_1_12281 s) (ec53842_1252_1_12080 s) ec53842_1252_1_9239 ec53842_1252_1_8575 (ec53842_1252_1_21398 c k s p B ec53842_1252_1_6454 (ec53842_1252_1_12281 s) (ec53842_1252_1_21371 c k s p B) (ec53842_1252_1_21740 c k s p B)) (ec53842_1252_1_22178 c k s p B)

private theorem ec53842_1252_1_22613 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9239 ec53842_1252_1_8575) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22612 c k s p B (ec53842_1252_1_13163 s)

private theorem ec53842_1252_1_22615 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_2573 (ec53842_1252_1_20589 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_2573 (ec53842_1252_1_19984 s B) (ec53842_1252_1_20589 c k s p) (ec53842_1252_1_22578 c k s p B)

private theorem ec53842_1252_1_22638 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 8191999)) ec53842_1252_1_10582) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_10582 Bool.false (nat_lit 8191999) (ec53842_1252_1_22613 c k s p B)

private theorem ec53842_1252_1_22641 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_2432 (ec53842_1252_1_20549 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_2432 (ec53842_1252_1_11868 s) (ec53842_1252_1_20549 c k s p) (ec53842_1252_1_22615 c k s p B)

private theorem ec53842_1252_1_22642 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_11868 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7083 ec53842_1252_1_2432) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21398 c k s p B ec53842_1252_1_2432 (ec53842_1252_1_11868 s) (ec53842_1252_1_20549 c k s p) (ec53842_1252_1_22615 c k s p B)

private theorem ec53842_1252_1_22668 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (ec53842_1252_1_12288 s) ec53842_1252_1_7250 → @Eq Real (ec53842_1252_1_12288 s) (ec53842_1252_1_11868 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_7906 ec53842_1252_1_7250) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21413 c k s p B (ec53842_1252_1_11868 s) (ec53842_1252_1_12288 s) ec53842_1252_1_7906 ec53842_1252_1_7250 (ec53842_1252_1_22642 c k s p B)

private theorem ec53842_1252_1_22673 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_2178 (ec53842_1252_1_20517 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_2178 (ec53842_1252_1_12169 k) (ec53842_1252_1_20517 c k s p) (ec53842_1252_1_22641 c k s p B)

private theorem ec53842_1252_1_22702 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_1848) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_1848 (ec53842_1252_1_11895 k) (ec53842_1252_1_20437 c s p) (ec53842_1252_1_22673 c k s p B)

private theorem ec53842_1252_1_22703 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_1848 (ec53842_1252_1_20437 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_1848 (ec53842_1252_1_11895 k) (ec53842_1252_1_20437 c s p) (ec53842_1252_1_22673 c k s p B)

private theorem ec53842_1252_1_22723 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_6461 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_1790) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_1790 (ec53842_1252_1_6461 c) (ec53842_1252_1_20368 s p) (ec53842_1252_1_22703 c k s p B)

private theorem ec53842_1252_1_22724 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_1790 (ec53842_1252_1_20368 s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_1790 (ec53842_1252_1_6461 c) (ec53842_1252_1_20368 s p) (ec53842_1252_1_22703 c k s p B)

private theorem ec53842_1252_1_22725 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_6461 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7083 ec53842_1252_1_1790) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21398 c k s p B ec53842_1252_1_1790 (ec53842_1252_1_6461 c) (ec53842_1252_1_20368 s p) (ec53842_1252_1_22703 c k s p B)

private theorem ec53842_1252_1_22737 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (ec53842_1252_1_11895 k) ec53842_1252_1_7786 → @LT.lt Real Real.instLT (ec53842_1252_1_6461 c) (ec53842_1252_1_11895 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_7633 ec53842_1252_1_7786) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21417 c k s p B (ec53842_1252_1_6461 c) (ec53842_1252_1_11895 k) ec53842_1252_1_7633 ec53842_1252_1_7786 (ec53842_1252_1_22725 c k s p B)

private theorem ec53842_1252_1_22739 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_1115 (ec53842_1252_1_20261 s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_1115 (ec53842_1252_1_12512 s) (ec53842_1252_1_20261 s p) (ec53842_1252_1_22724 c k s p B)

private theorem ec53842_1252_1_22757 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_729 (ec53842_1252_1_13127 s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_729 (ec53842_1252_1_20096 s p) (ec53842_1252_1_13127 s) (ec53842_1252_1_22739 c k s p B)

private theorem ec53842_1252_1_22759 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_20096 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7083 ec53842_1252_1_729) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21398 c k s p B ec53842_1252_1_729 (ec53842_1252_1_20096 s p) (ec53842_1252_1_13127 s) (ec53842_1252_1_22739 c k s p B)

private theorem ec53842_1252_1_22776 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_2813) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7083 ec53842_1252_1_460) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21398 c k s p B ec53842_1252_1_460 ec53842_1252_1_2813 (ec53842_1252_1_12773 s) (ec53842_1252_1_22757 c k s p B)

private theorem ec53842_1252_1_22777 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_460 (ec53842_1252_1_12773 s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_460 ec53842_1252_1_2813 (ec53842_1252_1_12773 s) (ec53842_1252_1_22757 c k s p B)

private theorem ec53842_1252_1_22779 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (ec53842_1252_1_20061 s p) ec53842_1252_1_9057 → @Eq Real (ec53842_1252_1_20096 s p) (ec53842_1252_1_20061 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_7448 ec53842_1252_1_9057) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21419 c k s p B (ec53842_1252_1_20096 s p) (ec53842_1252_1_20061 s p) ec53842_1252_1_7448 ec53842_1252_1_9057 (ec53842_1252_1_22759 c k s p B)

private theorem ec53842_1252_1_22787 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_12278 s) (ec53842_1252_1_11881 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8779 ec53842_1252_1_8980) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21419 c k s p B (ec53842_1252_1_12278 s) (ec53842_1252_1_11881 s) ec53842_1252_1_8779 ec53842_1252_1_8980 (ec53842_1252_1_21398 c k s p B ec53842_1252_1_4988 (ec53842_1252_1_12278 s) (ec53842_1252_1_21315 c k s p B) (ec53842_1252_1_22023 c k s p B)) (ec53842_1252_1_22004 c k s p B)

private theorem ec53842_1252_1_22788 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8779 ec53842_1252_1_8980) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22787 c k s p B (ec53842_1252_1_12064 s)

private theorem ec53842_1252_1_22797 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_12288 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_171) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_171 (ec53842_1252_1_12288 s) ec53842_1252_1_1379 (ec53842_1252_1_22777 c k s p B)

private theorem ec53842_1252_1_22798 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_171 ec53842_1252_1_1379 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_171 (ec53842_1252_1_12288 s) ec53842_1252_1_1379 (ec53842_1252_1_22777 c k s p B)

private theorem ec53842_1252_1_22799 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12288 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_7083 ec53842_1252_1_171) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21398 c k s p B ec53842_1252_1_171 (ec53842_1252_1_12288 s) ec53842_1252_1_1379 (ec53842_1252_1_22777 c k s p B)

private theorem ec53842_1252_1_22800 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53842_1252_1_2813)) (Nat.mul (nat_lit 100) ec53842_1252_1_7348) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21421 c k s p B ec53842_1252_1_2813 ec53842_1252_1_7348 (nat_lit 100) (ec53842_1252_1_22776 c k s p B)

private theorem ec53842_1252_1_22810 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 268251955199)) ec53842_1252_1_10542) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_10542 Bool.false (nat_lit 268251955199) (ec53842_1252_1_22788 c k s p B)

private theorem ec53842_1252_1_22816 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 (nat_lit 1)) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1951035452224365405039452209157621699911154500)) (ec53842_1252_1_22798 c k s p B)

private theorem ec53842_1252_1_22817 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_956 ec53842_1252_1_7281 → @LT.lt Real Real.instLT ec53842_1252_1_3016 ec53842_1252_1_956 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_7486 ec53842_1252_1_7281) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21417 c k s p B ec53842_1252_1_3016 ec53842_1252_1_956 ec53842_1252_1_7486 ec53842_1252_1_7281 (ec53842_1252_1_22800 c k s p B)

private theorem ec53842_1252_1_22820 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_10717 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10560 ec53842_1252_1_10717) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_10560 ec53842_1252_1_10717 Bool.false Bool.false (ec53842_1252_1_22810 c k s p B)

private theorem ec53842_1252_1_22829 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_7195) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21424 c k s p B (nat_lit 1048576) (ec53842_1252_1_22816 c k s p B)

private theorem ec53842_1252_1_22831 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53842_1252_1_576) (Nat.mul (nat_lit 70) ec53842_1252_1_7195) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21424 c k s p B (nat_lit 70) (ec53842_1252_1_22816 c k s p B)

private theorem ec53842_1252_1_22849 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add (nat_lit 0) ec53842_1252_1_7195) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21417 c k s p B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_7195 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_21397 c k s p B)) (ec53842_1252_1_22816 c k s p B)

private theorem ec53842_1252_1_22851 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add (nat_lit 0) ec53842_1252_1_7195) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22849 c k s p B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_1252_1_22866 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 487758863056091350810357333021681277827317759)) ec53842_1252_1_7262) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_7262 Bool.true (nat_lit 487758863056091350810357333021681277827317759) (ec53842_1252_1_22851 c k s p B)

private theorem ec53842_1252_1_22883 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_11838 s) (ec53842_1252_1_11914 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8709 ec53842_1252_1_8821) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22074 c k s p B (ec53842_1252_1_21395 c k s p B ec53842_1252_1_5125 (ec53842_1252_1_11914 s) (ec53842_1252_1_21322 c k s p B) (ec53842_1252_1_22017 c k s p B))

private theorem ec53842_1252_1_22884 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8709 ec53842_1252_1_8821) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22883 c k s p B (ec53842_1252_1_11736 s)

private theorem ec53842_1252_1_22896 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 5734399)) ec53842_1252_1_10484) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_10484 Bool.false (nat_lit 5734399) (ec53842_1252_1_22884 c k s p B)

private theorem ec53842_1252_1_22917 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_20288 s p) (ec53842_1252_1_20294 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8321 ec53842_1252_1_9017) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22458 c k s p B (ec53842_1252_1_21395 c k s p B ec53842_1252_1_5692 (ec53842_1252_1_20294 s p) (ec53842_1252_1_21349 c k s p B) (ec53842_1252_1_21974 c k s p B))

private theorem ec53842_1252_1_22984 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8321 ec53842_1252_1_9017) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22917 c k s p B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_20218 s p) (ec53842_1252_1_20240 s p) (ec53842_1252_1_20279 s p (ec53842_1252_1_20218 s p) (ec53842_1252_1_20240 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_20218 s p)) (ec53842_1252_1_20267 s p) (ec53842_1252_1_11915 s)))

private theorem ec53842_1252_1_22997 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 8191999)) ec53842_1252_1_10447) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_10447 Bool.false (nat_lit 8191999) (ec53842_1252_1_22984 c k s p B)

private theorem ec53842_1252_1_23010 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_10300 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10478 ec53842_1252_1_10300) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_10478 ec53842_1252_1_10300 Bool.false Bool.false (ec53842_1252_1_22997 c k s p B)

private theorem ec53842_1252_1_23038 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_12342 s) (ec53842_1252_1_12462 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9180 ec53842_1252_1_7325) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21419 c k s p B (ec53842_1252_1_12342 s) (ec53842_1252_1_12462 s) ec53842_1252_1_9180 ec53842_1252_1_7325 (ec53842_1252_1_21398 c k s p B ec53842_1252_1_6381 (ec53842_1252_1_12342 s) (ec53842_1252_1_21369 c k s p B) (ec53842_1252_1_21788 c k s p B)) (ec53842_1252_1_22799 c k s p B)

private theorem ec53842_1252_1_23039 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9180 ec53842_1252_1_7325) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23038 c k s p B (ec53842_1252_1_12340 s)

private theorem ec53842_1252_1_23041 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_12080 s) (ec53842_1252_1_12219 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8579 ec53842_1252_1_8650) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22225 c k s p B (ec53842_1252_1_22101 c k s p B)

private theorem ec53842_1252_1_23042 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8579 ec53842_1252_1_8650) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23041 c k s p B (ec53842_1252_1_12067 s)

private theorem ec53842_1252_1_23049 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 268251955199)) ec53842_1252_1_10305) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_10305 Bool.false (nat_lit 268251955199) (ec53842_1252_1_23039 c k s p B)

private theorem ec53842_1252_1_23050 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 8191999)) ec53842_1252_1_10404) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_10404 Bool.false (nat_lit 8191999) (ec53842_1252_1_23042 c k s p B)

private theorem ec53842_1252_1_23060 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_9830 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10338 ec53842_1252_1_9830) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_10338 ec53842_1252_1_9830 Bool.false Bool.false (ec53842_1252_1_23049 c k s p B)

private theorem ec53842_1252_1_23061 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_10512 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10428 ec53842_1252_1_10512) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_10428 ec53842_1252_1_10512 Bool.false Bool.false (ec53842_1252_1_23050 c k s p B)

private theorem ec53842_1252_1_23093 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_20096 s p) (ec53842_1252_1_20061 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_7448 ec53842_1252_1_9057) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22779 c k s p B (ec53842_1252_1_21395 c k s p B ec53842_1252_1_5841 (ec53842_1252_1_20061 s p) (ec53842_1252_1_21355 c k s p B) (ec53842_1252_1_21953 c k s p B))

private theorem ec53842_1252_1_23103 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_7448 ec53842_1252_1_9057) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23093 c k s p B (ec53842_1252_1_21318 s p)

private theorem ec53842_1252_1_23106 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_12419 s) (ec53842_1252_1_12370 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8767 ec53842_1252_1_8212) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22055 c k s p B (ec53842_1252_1_22503 c k s p B)

private theorem ec53842_1252_1_23107 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8767 ec53842_1252_1_8212) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23106 c k s p B (ec53842_1252_1_12341 s)

private theorem ec53842_1252_1_23119 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 8191999)) ec53842_1252_1_10275) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_10275 Bool.false (nat_lit 8191999) (ec53842_1252_1_23103 c k s p B)

private theorem ec53842_1252_1_23124 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 268251955199)) ec53842_1252_1_10337) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_10337 Bool.false (nat_lit 268251955199) (ec53842_1252_1_23107 c k s p B)

private theorem ec53842_1252_1_23136 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LE.le Real Real.instLE (ec53842_1252_1_939 c) (ec53842_1252_1_6461 c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8935 ec53842_1252_1_7625) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21407 c k s p B (ec53842_1252_1_939 c) (ec53842_1252_1_6461 c) ec53842_1252_1_8935 ec53842_1252_1_7625 (ec53842_1252_1_21421 c k s p B (ec53842_1252_1_614 c) ec53842_1252_1_8863 (nat_lit 1048576) (ec53842_1252_1_21398 c k s p B ec53842_1252_1_5282 (ec53842_1252_1_614 c) (ec53842_1252_1_21326 c k s p B) (ec53842_1252_1_22013 c k s p B))) (ec53842_1252_1_22723 c k s p B)

private theorem ec53842_1252_1_23137 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8935 ec53842_1252_1_7625) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23136 c k s p B (ec53842_1252_1_11045 c)

private theorem ec53842_1252_1_23140 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 255824)) ec53842_1252_1_10265) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_10265 Bool.false (nat_lit 255824) (ec53842_1252_1_23137 c k s p B)

private theorem ec53842_1252_1_23147 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11881 s) ec53842_1252_1_965) (Nat.add ec53842_1252_1_8980 ec53842_1252_1_7324) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21404 c k s p B (ec53842_1252_1_11881 s) ec53842_1252_1_965 ec53842_1252_1_8980 ec53842_1252_1_7324 (ec53842_1252_1_22004 c k s p B) (ec53842_1252_1_22829 c k s p B)

private theorem ec53842_1252_1_23148 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_10999 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10283 ec53842_1252_1_10999) (Bool.or Bool.false Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_10283 ec53842_1252_1_10999 Bool.false Bool.true (ec53842_1252_1_23140 c k s p B)

private theorem ec53842_1252_1_23166 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_19973 s p) (ec53842_1252_1_19923 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8164 ec53842_1252_1_8261) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22572 c k s p B (ec53842_1252_1_22465 c k s p B)

private theorem ec53842_1252_1_23168 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8164 ec53842_1252_1_8261) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23166 c k s p B (ec53842_1252_1_20014 s p)

private theorem ec53842_1252_1_23173 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 8191999)) ec53842_1252_1_10160) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_10160 Bool.false (nat_lit 8191999) (ec53842_1252_1_23168 c k s p B)

private theorem ec53842_1252_1_23180 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_10601 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10211 ec53842_1252_1_10601) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_10211 ec53842_1252_1_10601 Bool.false Bool.false (ec53842_1252_1_23173 c k s p B)

private theorem ec53842_1252_1_23211 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10560 ec53842_1252_1_10717) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22820 c k s p B (ec53842_1252_1_22300 c k s p B)

private theorem ec53842_1252_1_23215 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_11428 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_11283 ec53842_1252_1_11428) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_11283 ec53842_1252_1_11428 Bool.false Bool.false (ec53842_1252_1_23211 c k s p B)

private theorem ec53842_1252_1_23238 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_12410 s) (ec53842_1252_1_12230 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9170 ec53842_1252_1_10220) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21417 c k s p B (ec53842_1252_1_12410 s) (ec53842_1252_1_12230 s) ec53842_1252_1_9170 ec53842_1252_1_10220 (ec53842_1252_1_21421 c k s p B (ec53842_1252_1_12120 s) ec53842_1252_1_9116 (nat_lit 65536) (ec53842_1252_1_21398 c k s p B ec53842_1252_1_6092 (ec53842_1252_1_12120 s) (ec53842_1252_1_21364 c k s p B) (ec53842_1252_1_21883 c k s p B))) (ec53842_1252_1_23147 c k s p B)

private theorem ec53842_1252_1_23239 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9170 ec53842_1252_1_10220) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23238 c k s p B (ec53842_1252_1_13000 s)

private theorem ec53842_1252_1_23246 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 68404248575999)) ec53842_1252_1_10991) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_10991 Bool.true (nat_lit 68404248575999) (ec53842_1252_1_23239 c k s p B)

private theorem ec53842_1252_1_23252 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_6461 c) (ec53842_1252_1_11895 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_7633 ec53842_1252_1_7786) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22737 c k s p B (ec53842_1252_1_22702 c k s p B)

private theorem ec53842_1252_1_23253 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_7633 ec53842_1252_1_7786) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23252 c k s p B (ec53842_1252_1_19959 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_23256 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 255824)) ec53842_1252_1_9836) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_9836 Bool.true (nat_lit 255824) (ec53842_1252_1_23253 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_23257 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_1252_1_12288 s) (ec53842_1252_1_11868 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_7906 ec53842_1252_1_7250) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22668 c k s p B (ec53842_1252_1_22797 c k s p B)

private theorem ec53842_1252_1_23258 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_7906 ec53842_1252_1_7250) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23257 c k s p B (ec53842_1252_1_12054 s)

private theorem ec53842_1252_1_23259 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_7429 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9882 ec53842_1252_1_7429) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_9882 ec53842_1252_1_7429 Bool.true Bool.true (ec53842_1252_1_23256 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_23260 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 268251955199)) ec53842_1252_1_9775) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_9775 Bool.false (nat_lit 268251955199) (ec53842_1252_1_23258 c k s p B)

private theorem ec53842_1252_1_23287 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT ec53842_1252_1_3016 ec53842_1252_1_956 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_7486 ec53842_1252_1_7281) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22817 c k s p B (ec53842_1252_1_22831 c k s p B)

private theorem ec53842_1252_1_23288 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_7486 ec53842_1252_1_7281) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23287 c k s p B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec53842_1252_1_23293 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 2682601471)) ec53842_1252_1_9597) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_9597 Bool.true (nat_lit 2682601471) (ec53842_1252_1_23288 c k s p B)

private theorem ec53842_1252_1_23296 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_10359 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9650 ec53842_1252_1_10359) (Bool.or Bool.true Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_9650 ec53842_1252_1_10359 Bool.true Bool.false (ec53842_1252_1_23293 c k s p B)

private theorem ec53842_1252_1_23349 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10428 ec53842_1252_1_10512) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23061 c k s p B (ec53842_1252_1_22896 c k s p B)

private theorem ec53842_1252_1_23353 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10211 ec53842_1252_1_10601) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23180 c k s p B (ec53842_1252_1_22638 c k s p B)

private theorem ec53842_1252_1_23358 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_11233 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_11217 ec53842_1252_1_11233) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_11217 ec53842_1252_1_11233 Bool.false Bool.false (ec53842_1252_1_23353 c k s p B)

private theorem ec53842_1252_1_23363 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10478 ec53842_1252_1_10300) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23010 c k s p B (ec53842_1252_1_23119 c k s p B)

private theorem ec53842_1252_1_23364 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_11486 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_11207 ec53842_1252_1_11486) (Bool.or Bool.false Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_11207 ec53842_1252_1_11486 Bool.false Bool.true (ec53842_1252_1_23363 c k s p B)

private theorem ec53842_1252_1_23393 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9882 ec53842_1252_1_7429) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23259 ι ec_h0 C c S k genericMarker s p B (ec53842_1252_1_22866 c k s p B)

private theorem ec53842_1252_1_23394 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_11106 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10646 ec53842_1252_1_11106) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_10646 ec53842_1252_1_11106 Bool.true Bool.true (ec53842_1252_1_23393 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_23407 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10338 ec53842_1252_1_9830) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23060 c k s p B (ec53842_1252_1_23260 c k s p B)

private theorem ec53842_1252_1_23415 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10283 ec53842_1252_1_10999) (Bool.or Bool.false Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23148 c k s p B (ec53842_1252_1_23246 c k s p B)

private theorem ec53842_1252_1_23424 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10823 ec53842_1252_1_11120) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_10823 ec53842_1252_1_11120 Bool.false Bool.false (ec53842_1252_1_21416 c k s p B ec53842_1252_1_10806 Bool.false (nat_lit 16383999) (ec53842_1252_1_21419 c k s p B (ec53842_1252_1_12166 s) (ec53842_1252_1_12135 s) ec53842_1252_1_9318 ec53842_1252_1_9380 (ec53842_1252_1_21398 c k s p B ec53842_1252_1_6696 (ec53842_1252_1_12166 s) (ec53842_1252_1_21379 c k s p B) (ec53842_1252_1_21604 c k s p B)) (ec53842_1252_1_21531 c k s p B) (ec53842_1252_1_12061 s))) (ec53842_1252_1_23407 c k s p B)

private theorem ec53842_1252_1_23426 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9650 ec53842_1252_1_10359) (Bool.or Bool.true Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23296 c k s p B (ec53842_1252_1_23124 c k s p B)

private theorem ec53842_1252_1_23448 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10727 ec53842_1252_1_11330) (Bool.or Bool.false Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_22258 c k s p B (ec53842_1252_1_23415 c k s p B)

private theorem ec53842_1252_1_23497 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_11217 ec53842_1252_1_11233) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23358 c k s p B (ec53842_1252_1_23349 c k s p B)

private theorem ec53842_1252_1_23498 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_11577 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_11511 ec53842_1252_1_11577) (Bool.or Bool.false Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_11511 ec53842_1252_1_11577 Bool.false Bool.true (ec53842_1252_1_23497 c k s p B)

private theorem ec53842_1252_1_23503 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_11283 ec53842_1252_1_11428) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23215 c k s p B (ec53842_1252_1_23424 c k s p B)

private theorem ec53842_1252_1_23524 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_10646 ec53842_1252_1_11106) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23394 ι ec_h0 C c S k genericMarker s p B (ec53842_1252_1_23426 c k s p B)

private theorem ec53842_1252_1_23525 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_11563 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_11399 ec53842_1252_1_11563) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_11399 ec53842_1252_1_11563 Bool.true Bool.false (ec53842_1252_1_23524 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_23528 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_11207 ec53842_1252_1_11486) (Bool.or Bool.false Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23364 c k s p B (ec53842_1252_1_23448 c k s p B)

private theorem ec53842_1252_1_23603 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_11511 ec53842_1252_1_11577) (Bool.or Bool.false Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23498 c k s p B (ec53842_1252_1_23528 c k s p B)

private theorem ec53842_1252_1_23604 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_11399 ec53842_1252_1_11563) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23525 ι ec_h0 C c S k genericMarker s p B (ec53842_1252_1_23503 c k s p B)

private theorem ec53842_1252_1_23605 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_11656 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_11640 ec53842_1252_1_11656) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_11640 ec53842_1252_1_11656 Bool.true Bool.true (ec53842_1252_1_23604 ι ec_h0 C c S k genericMarker s p B)

private theorem ec53842_1252_1_23719 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_11640 ec53842_1252_1_11656) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23605 ι ec_h0 C c S k genericMarker s p B (ec53842_1252_1_23603 c k s p B)

private theorem ec53842_1252_1_23720_s841_oai :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_11697 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_11691 ec53842_1252_1_11697) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_11691 ec53842_1252_1_11697 Bool.true Bool.true (ec53842_1252_1_23719 ι ec_h0 C c S k genericMarker s p B)

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23720_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23720_s841_oai
