-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23527_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:51:35.772208+00:00
-- url     : https://prove2.me/submissions/047feda0-55ae-4a17-adeb-8b54da6cbe6b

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
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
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
import Theorems.hex_12.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_s841
import Theorems.hex_5d.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_8b.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_5b.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_s841
import Theorems.hex_7a.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_2d.hex_64.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_20120_s841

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

private theorem den_ge (b : Bool) : 69 / 100 < den b := by
  cases b
  · norm_num [den]
  · simpa [den] using lt_trans (by norm_num) Real.log_two_gt_d9

private theorem den_pos (b : Bool) : 0 < den b := lt_trans (by norm_num) (den_ge b)

theorem L_neg (b : Bool) (x : ℝ) : L b (-x) = L b x := by rw [L_eq, L_eq, Real.log_neg_eq_log]

private theorem L_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    L b (x * y) = L b x + L b y := by simp [L_eq, Real.log_mul hx hy, add_div]

private theorem L_le (hx : 0 < x) (h : x ≤ y) : L b x ≤ L b y := by
  rw [L_eq, L_eq]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (den_pos b).le

local infixl:65 " +ₗ " => RealTerm.add
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]

private theorem pos {n d : Nat} (h : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    0 < (n : ℝ) ∧ 0 < (d : ℝ) :=
  ⟨Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1),
   Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).2)⟩

private theorem Lsign (s : Bool) (x : ℝ) : L b (sgn s x) = L b x := by
  cases s <;> simp [sgn, L_neg]

theorem lift (b : Bool) (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n d)
    (p : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    (0 < x → L b z = L b x +ₗ K b n d) ∧
    (x < 0 → L b z = L b x +ₗ K b n d) := by
  unfold Scale at h
  rw [h, Lsign, RealTerm.add, add_comm (L b x)]
  have u := (div_pos (pos p).1 (pos p).2).ne'
  exact ⟨fun hx => L_mul u hx.ne', fun hx => L_mul u hx.ne⟩

theorem K2 (b : Bool) : K b 2 1 = L b 2 := by simp [K]

private theorem Kpow (b : Bool) (n k : Nat) :
    L b ↑(n ^ k : Nat) = k ⋆ₗ K b n 1 := by
  simp [K, L_eq, Real.log_pow, RealTerm.scale, mul_div_assoc]

theorem Kpower (b : Bool) (n k u : Nat) (e : n.beq (u ^ k) = true) :
    K b n 1 = k ⋆ₗ K b u 1 := by
  rw [Nat.eq_of_beq_eq_true e, K, Nat.cast_one, div_one, Kpow]

theorem enclose (b : Bool) (n d l u : Nat) (p : (1 : Nat).ble n = true)
    (h : (((1 : ℕ) <<< l).ble (n ^ d) && (n ^ d).ble (1 <<< u)) = true) :
    l ⋆ₗ L b 2 ≤ d ⋆ₗ K b n 1 ∧
    d ⋆ₗ K b n 1 ≤ u ⋆ₗ L b 2 := by
  rw [← K2, ← Kpow, ← Kpow, ← Kpow]
  simp only [Nat.shiftLeft_eq, one_mul] at h
  obtain ⟨hl, hu⟩ := Bool.and_eq_true_iff.mp h
  have hn : 0 < n := Nat.le_of_ble_eq_true p
  exact ⟨L_le (by positivity) (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hl)),
    L_le (by positivity) (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hu))⟩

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

namespace OAI.NumberTheory.Transcendence.Arith.Scl

theorem chainWS (a b c : ℝ) (x : a ≤ b) (y : b < c) : a < c := x.trans_lt y

end OAI.NumberTheory.Transcendence.Arith.Scl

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

private theorem ec53842_1252_1_755 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_789 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_794 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec53842_1252_1_378 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_803 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s ec53842_1252_1_378 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_826 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_910 :
    ∀ (y : Real), @LE.le Real Real.instLE ec53842_1252_1_576 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_576 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec53842_1252_1_576

private theorem ec53842_1252_1_924 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_976 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 → @LE.le Real Real.instLE ec53842_1252_1_576 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576

private theorem ec53842_1252_1_1809 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_4864 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_1252_1_4813 → @LE.le Real Real.instLE x ec53842_1252_1_4813 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_1252_1_4813

private theorem ec53842_1252_1_4870 :
    @LE.le Real Real.instLE ec53842_1252_1_4813 ec53842_1252_1_4813 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_1252_1_4813

private theorem ec53842_1252_1_4977 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_4813 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_4813 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec53842_1252_1_4813

private theorem ec53842_1252_1_4993 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_4813 n x → @LT.lt Real Real.instLT ec53842_1252_1_4813 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec53842_1252_1_4813

private theorem ec53842_1252_1_4994 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_1252_1_4813 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_1252_1_4813) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_1252_1_4813) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_1252_1_4813 (nat_lit 1048576)

private theorem ec53842_1252_1_4996 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_4813 → @LT.lt Real Real.instLT ec53842_1252_1_4813 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_4813

private theorem ec53842_1252_1_6404 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5910 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5910) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  ec53842_1252_1_755 ec53842_1252_1_5910

private theorem ec53842_1252_1_6414 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5910 ec53842_1252_1_378 ec53842_1252_1_5910 :=
  ec53842_1252_1_803 ec53842_1252_1_5910

private theorem ec53842_1252_1_6424 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5910 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5910) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  ec53842_1252_1_789 ec53842_1252_1_5910

private theorem ec53842_1252_1_9927 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5910 ec53842_1252_1_85 ec53842_1252_1_1697 :=
  ec53842_1252_1_826 ec53842_1252_1_5910 ec53842_1252_1_85 ec53842_1252_1_4813 ec53842_1252_1_1697 ec53842_1252_1_6414

private theorem ec53842_1252_1_11637 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_4813 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_4813 (ec53842_1252_1_794 ec53842_1252_1_5910 ec53842_1252_1_3986 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_4813 (nat_lit 0) ec53842_1252_1_1162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_1252_1_6416) (ec53842_1252_1_6404 ec53842_1252_1_85 ec53842_1252_1_4813 ec53842_1252_1_1697 ec53842_1252_1_6414) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_6416 ec53842_1252_1_1808 ec53842_1252_1_2577 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_6416 ec53842_1252_1_1071 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_6416 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_1252_1_6416) (ec53842_1252_1_6424 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_1252_1_9927) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_1252_1_6416 ec53842_1252_1_965 ec53842_1252_1_4813 ec53842_1252_1_1274 ec53842_1252_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_6416 ec53842_1252_1_576 ec53842_1252_1_749 (nat_lit 1048576) (ec53842_1252_1_6404 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_1252_1_9927)) (ec53842_1252_1_6424 ec53842_1252_1_85 ec53842_1252_1_4813 ec53842_1252_1_1697 ec53842_1252_1_6414) (ec53842_1252_1_4994 ec53842_1252_1_576 (ec53842_1252_1_4864 ec53842_1252_1_960 ec53842_1252_1_3971 ec53842_1252_1_4870)).1)))

private theorem ec53842_1252_1_11738 :
    ∀ (s n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (@LT.lt Real Real.instLT (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11739 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5267 c) (ec53842_1252_1_5677 c)) ec53842_1252_1_9202) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c)) ec53842_1252_1_9202)) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 ec53842_1252_1_5371 ec53842_1252_1_5850) ec53842_1252_1_7666) (ec53842_1252_1_10674 ι ec_h0 c))) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_10674 ι ec_h0 c) ec53842_1252_1_2204) ec53842_1252_1_4230)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ genericMarker.1.2.1.2

private theorem ec53842_1252_1_11797 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5267 c) (ec53842_1252_1_5677 c)) ec53842_1252_1_9202) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c)) ec53842_1252_1_9202)) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 ec53842_1252_1_5371 ec53842_1252_1_5850) ec53842_1252_1_7666) (ec53842_1252_1_10674 ι ec_h0 c))) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11739 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11867 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 ec53842_1252_1_5371 ec53842_1252_1_5850) ec53842_1252_1_7666) (ec53842_1252_1_10674 ι ec_h0 c)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11797 ι ec_h0 C c S k genericMarker).2

private theorem ec53842_1252_1_11936 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_430 ec53842_1252_1_5371 ec53842_1252_1_5850) ec53842_1252_1_7666) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11867 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11983 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11923 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11923 s))) (ec53842_1252_1_11923 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_11923 s)

private theorem ec53842_1252_1_12059 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11923 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11983 s).1

private theorem ec53842_1252_1_12229 :
    ∀ (k : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k)

private theorem ec53842_1252_1_12293 :
    ∀ (s : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_11970 s)

private theorem ec53842_1252_1_12313 :
    ∀ (k : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11895 k) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_11895 k)).2.1

private theorem ec53842_1252_1_12925 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ec53842_1252_1_5022 (ec53842_1252_1_239 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ @id (ec53842_1252_1_5022 (ec53842_1252_1_239 k)) (@ec53842_1252_1_429 ec53842_1252_1_5371 ec53842_1252_1_5850 k (ec53842_1252_1_11936 ι ec_h0 C c S k genericMarker).1)

private theorem ec53842_1252_1_12997 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11923 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11923 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_11923 s)).2.1 (ec53842_1252_1_11738 s ec53842_1252_1_507 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 15000))).1

private theorem ec53842_1252_1_13262 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_4813 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_4977 (nat_lit 2) (ec53842_1252_1_239 k) (ec53842_1252_1_12925 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13614 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_4813 (ec53842_1252_1_11895 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_4993 (nat_lit 2) (ec53842_1252_1_11895 k) (ec53842_1252_1_13262 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_14238 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12313 k (ec53842_1252_1_12229 k (ec53842_1252_1_4996 (ec53842_1252_1_11895 k) ec53842_1252_1_11637 (ec53842_1252_1_13614 ι ec_h0 C c S k genericMarker)))

private theorem ec53842_1252_1_19684 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12293 s B

private theorem ec53842_1252_1_19766 :
    ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) :=
  fun (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_910 B hB OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_1252_1_19786 :
    ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_976 B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 hB

private theorem ec53842_1252_1_19982 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_14238 ι ec_h0 C c S k genericMarker

private theorem ec53842_1252_1_20044 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19684 s B).1 (ec53842_1252_1_12059 s) (ec53842_1252_1_19786 B hB)

private theorem ec53842_1252_1_20051 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_888 (ec53842_1252_1_19703 s B)) (ec53842_1252_1_19703 s B) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53842_1252_1_888 (ec53842_1252_1_19703 s B) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec53842_1252_1_20319 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19684 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_1252_1_20044 s B hB)

private theorem ec53842_1252_1_20537 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19775 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec53842_1252_1_19775 s B) (ec53842_1252_1_19703 s B) Bool.false (nat_lit 2) (nat_lit 1) (ec53842_1252_1_20051 s B) (@Eq.refl Bool Bool.true)).1 (ec53842_1252_1_20044 s B hB)

private theorem ec53842_1252_1_21277 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529441223911200) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529441223911200) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6800 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21278 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529441223911200) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529441223911200) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21279 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529441223911200) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529441223911200) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6800 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21280 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21282 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21283 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21284 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21285 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21286 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21287 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21290 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21291 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21293 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21294 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21296 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_2813 ec53842_1252_1_7299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_2813) (Nat.mul n ec53842_1252_1_7299) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21283 ι ec_h0 k d s B ec53842_1252_1_2813 ec53842_1252_1_7299

private theorem ec53842_1252_1_21298 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_576 ec53842_1252_1_6978 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_6978) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21283 ι ec_h0 k d s B ec53842_1252_1_576 ec53842_1252_1_6978

private theorem ec53842_1252_1_21460 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6666 (ec53842_1252_1_21268 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_6666 (ec53842_1252_1_12121 s) (ec53842_1252_1_21268 ι ec_h0 k d s B) (ec53842_1252_1_21280 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21519 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6624 (ec53842_1252_1_21262 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_6624 (ec53842_1252_1_19788 ι ec_h0 d) (ec53842_1252_1_21262 ι ec_h0 k d s B) (ec53842_1252_1_21460 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21563 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6502 (ec53842_1252_1_21245 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_6502 (ec53842_1252_1_19834 ι ec_h0 d s) (ec53842_1252_1_21245 ι ec_h0 k d s B) (ec53842_1252_1_21519 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21600 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6365 (ec53842_1252_1_21217 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_6365 (ec53842_1252_1_11878 s) (ec53842_1252_1_21217 ι ec_h0 k d s B) (ec53842_1252_1_21563 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21637 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6213 (ec53842_1252_1_21177 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_6213 (ec53842_1252_1_12175 s) (ec53842_1252_1_21177 ι ec_h0 k d s B) (ec53842_1252_1_21600 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21687 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6101 (ec53842_1252_1_21155 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_6101 (ec53842_1252_1_11923 s) (ec53842_1252_1_21155 ι ec_h0 k d s B) (ec53842_1252_1_21637 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21720 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5898 (ec53842_1252_1_21111 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5898 (ec53842_1252_1_19836 ι ec_h0 d s) (ec53842_1252_1_21111 ι ec_h0 k d s B) (ec53842_1252_1_21687 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21746 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5812 (ec53842_1252_1_21057 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5812 (ec53842_1252_1_19880 s B) (ec53842_1252_1_21057 ι ec_h0 k d s B) (ec53842_1252_1_21720 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21771 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5642 (ec53842_1252_1_20988 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5642 (ec53842_1252_1_19818 ι ec_h0 d s) (ec53842_1252_1_20988 ι ec_h0 k d s B) (ec53842_1252_1_21746 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21793 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5488 (ec53842_1252_1_20965 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5488 (ec53842_1252_1_19846 ι ec_h0 d s) (ec53842_1252_1_20965 ι ec_h0 k d s B) (ec53842_1252_1_21771 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21818 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5425 (ec53842_1252_1_20911 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5425 (ec53842_1252_1_19823 ι ec_h0 d s) (ec53842_1252_1_20911 ι ec_h0 k d s B) (ec53842_1252_1_21793 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21839 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5229 (ec53842_1252_1_20900 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5229 ec53842_1252_1_328 (ec53842_1252_1_20900 ι ec_h0 k d s B) (ec53842_1252_1_21818 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21861 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5113 (ec53842_1252_1_20877 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5113 (ec53842_1252_1_19754 B) (ec53842_1252_1_20877 ι ec_h0 k d s B) (ec53842_1252_1_21839 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21880 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_4986 (ec53842_1252_1_20869 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_4986 ec53842_1252_1_331 (ec53842_1252_1_20869 ι ec_h0 k d s B) (ec53842_1252_1_21861 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21903 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_327) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6800 ec53842_1252_1_4746) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_4746 ec53842_1252_1_327 (ec53842_1252_1_20834 ι ec_h0 k d s B) (ec53842_1252_1_21880 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21904 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_4746 (ec53842_1252_1_20834 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_4746 ec53842_1252_1_327 (ec53842_1252_1_20834 ι ec_h0 k d s B) (ec53842_1252_1_21880 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21920 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_4615 (ec53842_1252_1_20803 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_4615 (ec53842_1252_1_12272 s) (ec53842_1252_1_20803 ι ec_h0 k d s B) (ec53842_1252_1_21904 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21934 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_4452 (ec53842_1252_1_20754 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_4452 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20754 ι ec_h0 k d s B) (ec53842_1252_1_21920 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21944 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_4182 (ec53842_1252_1_20729 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_4182 ec53842_1252_1_326 (ec53842_1252_1_20729 ι ec_h0 k d s B) (ec53842_1252_1_21934 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21958 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_4059 (ec53842_1252_1_20684 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_4059 (ec53842_1252_1_19868 ι ec_h0 d s) (ec53842_1252_1_20684 ι ec_h0 k d s B) (ec53842_1252_1_21944 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21966 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_3809 (ec53842_1252_1_20641 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_3809 (ec53842_1252_1_19851 ι ec_h0 d s) (ec53842_1252_1_20641 ι ec_h0 k d s B) (ec53842_1252_1_21958 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21973 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_3632 (ec53842_1252_1_20599 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_3632 (ec53842_1252_1_19852 ι ec_h0 d s) (ec53842_1252_1_20599 ι ec_h0 k d s B) (ec53842_1252_1_21966 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21980 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_3532 (ec53842_1252_1_20568 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_3532 (ec53842_1252_1_19703 s B) (ec53842_1252_1_20568 ι ec_h0 k d s B) (ec53842_1252_1_21973 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21987 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_3352 (ec53842_1252_1_20503 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_3352 (ec53842_1252_1_19876 ι ec_h0 d s) (ec53842_1252_1_20503 ι ec_h0 k d s B) (ec53842_1252_1_21980 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21994 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_3058 (ec53842_1252_1_20418 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_3058 (ec53842_1252_1_12169 k) (ec53842_1252_1_20418 ι ec_h0 k d s B) (ec53842_1252_1_21987 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21998 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_2869 (ec53842_1252_1_20359 ι ec_h0 d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_2869 (ec53842_1252_1_11895 k) (ec53842_1252_1_20359 ι ec_h0 d s B) (ec53842_1252_1_21994 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22002 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_2676 (ec53842_1252_1_20121 ι ec_h0 d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_2676 (ec53842_1252_1_19874 ι ec_h0 d s) (ec53842_1252_1_20121 ι ec_h0 d s B) (ec53842_1252_1_21998 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22007 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_2435 (ec53842_1252_1_19806 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_2435 (ec53842_1252_1_19775 s B) (ec53842_1252_1_19806 ι ec_h0 d s) (ec53842_1252_1_22002 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22009 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_2210 (ec53842_1252_1_19858 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_2210 (ec53842_1252_1_19774 ι ec_h0 d) (ec53842_1252_1_19858 ι ec_h0 d s) (ec53842_1252_1_22007 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22012 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_1921 (ec53842_1252_1_19809 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_1921 (ec53842_1252_1_19808 ι ec_h0 d s) (ec53842_1252_1_19809 ι ec_h0 d s) (ec53842_1252_1_22009 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22015 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_1387 (ec53842_1252_1_19841 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_1387 (ec53842_1252_1_19798 ι ec_h0 d s) (ec53842_1252_1_19841 ι ec_h0 d s) (ec53842_1252_1_22012 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22016 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_1004 (ec53842_1252_1_19838 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_1004 (ec53842_1252_1_19855 ι ec_h0 d s) (ec53842_1252_1_19838 ι ec_h0 d s) (ec53842_1252_1_22015 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22018 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_655 (ec53842_1252_1_19816 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_655 ec53842_1252_1_2813 (ec53842_1252_1_19816 ι ec_h0 d s) (ec53842_1252_1_22016 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22019 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)) ec53842_1252_1_2813 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6800 ec53842_1252_1_655) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_655 ec53842_1252_1_2813 (ec53842_1252_1_19816 ι ec_h0 d s) (ec53842_1252_1_22016 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22021 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_508 ec53842_1252_1_3158 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_508 (ec53842_1252_1_19869 ι ec_h0 d s) ec53842_1252_1_3158 (ec53842_1252_1_22018 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22022 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_35 ec53842_1252_1_1772 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_35 ec53842_1252_1_984 ec53842_1252_1_1772 (ec53842_1252_1_22021 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22024 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6800 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21277 ι ec_h0 k d s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 872305872233851041640412622529441223911200)) (ec53842_1252_1_22022 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22026 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_6978) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21298 ι ec_h0 k d s B (nat_lit 1048576) (ec53842_1252_1_22024 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22090 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19811 s B) ec53842_1252_1_327)) (Nat.add ec53842_1252_1_8502 ec53842_1252_1_8580) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21284 ι ec_h0 k d s B (ec53842_1252_1_19811 s B) ec53842_1252_1_327 ec53842_1252_1_8502 ec53842_1252_1_8580 (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_4452 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20754 ι ec_h0 k d s B) (ec53842_1252_1_21920 ι ec_h0 k d s B)) (ec53842_1252_1_21903 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22124 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (ec53842_1252_1_19880 s B) ec53842_1252_1_8981 → @Eq Real (ec53842_1252_1_19880 s B) (ec53842_1252_1_19936 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_10357 ec53842_1252_1_8981) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21286 ι ec_h0 k d s B (ec53842_1252_1_19936 s B) (ec53842_1252_1_19880 s B) ec53842_1252_1_10357 ec53842_1252_1_8981 (ec53842_1252_1_22090 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22275 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11923 s) ec53842_1252_1_965) (Nat.add ec53842_1252_1_9039 ec53842_1252_1_7060) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21290 ι ec_h0 k d s B (ec53842_1252_1_11923 s) ec53842_1252_1_965 ec53842_1252_1_9039 ec53842_1252_1_7060 (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_6101 (ec53842_1252_1_11923 s) (ec53842_1252_1_21155 ι ec_h0 k d s B) (ec53842_1252_1_21637 ι ec_h0 k d s B)) (ec53842_1252_1_22026 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22446 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @LE.le Real Real.instLE ec53842_1252_1_628 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec53842_1252_1_2813) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_8814 ec53842_1252_1_7419) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21291 ι ec_h0 k d s B ec53842_1252_1_628 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec53842_1252_1_2813) ec53842_1252_1_8814 ec53842_1252_1_7419 (ec53842_1252_1_21293 ι ec_h0 k d s B ec53842_1252_1_328 ec53842_1252_1_8783 (nat_lit 256) (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_5229 ec53842_1252_1_328 (ec53842_1252_1_20900 ι ec_h0 k d s B) (ec53842_1252_1_21818 ι ec_h0 k d s B))) (ec53842_1252_1_21296 ι ec_h0 k d s B (nat_lit 595) (ec53842_1252_1_22019 ι ec_h0 k d s B))

private theorem ec53842_1252_1_22447 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_8814 ec53842_1252_1_7419) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_22446 ι ec_h0 k d s B ec53842_1252_1_1809.2

private theorem ec53842_1252_1_22472 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ (nat_lit 716799)) ec53842_1252_1_10164) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_10164 Bool.false (nat_lit 716799) (ec53842_1252_1_22447 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22476 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @LE.le Real Real.instLE ec53842_1252_1_984 (ec53842_1252_1_19754 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_7011 ec53842_1252_1_8681) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21291 ι ec_h0 k d s B ec53842_1252_1_984 (ec53842_1252_1_19754 B) ec53842_1252_1_7011 ec53842_1252_1_8681 (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_35 ec53842_1252_1_984 ec53842_1252_1_1772 (ec53842_1252_1_22021 ι ec_h0 k d s B)) (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_5113 (ec53842_1252_1_19754 B) (ec53842_1252_1_20877 ι ec_h0 k d s B) (ec53842_1252_1_21839 ι ec_h0 k d s B))

private theorem ec53842_1252_1_22477 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_7011 ec53842_1252_1_8681) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_22476 ι ec_h0 k d s B (ec53842_1252_1_19766 B hB)

private theorem ec53842_1252_1_22487 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @Eq Real (ec53842_1252_1_19880 s B) (ec53842_1252_1_19936 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_10357 ec53842_1252_1_8981) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_22124 ι ec_h0 k d s B (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_5812 (ec53842_1252_1_19880 s B) (ec53842_1252_1_21057 ι ec_h0 k d s B) (ec53842_1252_1_21720 ι ec_h0 k d s B))

private theorem ec53842_1252_1_22493 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_10357 ec53842_1252_1_8981) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_22487 ι ec_h0 k d s B (ec53842_1252_1_20537 s B hB)

private theorem ec53842_1252_1_22501 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ (nat_lit 91750399)) ec53842_1252_1_10047) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_10047 Bool.false (nat_lit 91750399) (ec53842_1252_1_22477 ι ec_h0 k d s B hB)

private theorem ec53842_1252_1_22511 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ (nat_lit 91750399)) ec53842_1252_1_11006) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_11006 Bool.false (nat_lit 91750399) (ec53842_1252_1_22493 ι ec_h0 k d s B hB)

private theorem ec53842_1252_1_22516 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_10992 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_10080 ec53842_1252_1_10992) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_10080 ec53842_1252_1_10992 Bool.false Bool.true (ec53842_1252_1_22501 ι ec_h0 k d s B hB)

private theorem ec53842_1252_1_22525 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_10426 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_11015 ec53842_1252_1_10426) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_11015 ec53842_1252_1_10426 Bool.false Bool.false (ec53842_1252_1_22511 ι ec_h0 k d s B hB)

private theorem ec53842_1252_1_22530 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_12383 s) (ec53842_1252_1_12172 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_9135 ec53842_1252_1_10219) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21285 ι ec_h0 k d s B (ec53842_1252_1_12383 s) (ec53842_1252_1_12172 s) ec53842_1252_1_9135 ec53842_1252_1_10219 (ec53842_1252_1_21293 ι ec_h0 k d s B (ec53842_1252_1_12175 s) ec53842_1252_1_9097 (nat_lit 65536) (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_6213 (ec53842_1252_1_12175 s) (ec53842_1252_1_21177 ι ec_h0 k d s B) (ec53842_1252_1_21600 ι ec_h0 k d s B))) (ec53842_1252_1_22275 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22531 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_9135 ec53842_1252_1_10219) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_22530 ι ec_h0 k d s B (ec53842_1252_1_12997 s)

private theorem ec53842_1252_1_22548 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ (nat_lit 91750399)) ec53842_1252_1_10988) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_10988 Bool.true (nat_lit 91750399) (ec53842_1252_1_22531 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22647 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @Eq Real (ec53842_1252_1_19811 s B) (ec53842_1252_1_19860 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_10403 ec53842_1252_1_8503) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21286 ι ec_h0 k d s B (ec53842_1252_1_19860 s B) (ec53842_1252_1_19811 s B) ec53842_1252_1_10403 ec53842_1252_1_8503 (ec53842_1252_1_21284 ι ec_h0 k d s B (ec53842_1252_1_12272 s) (ec53842_1252_1_19754 B) ec53842_1252_1_8547 ec53842_1252_1_8691 (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_4615 (ec53842_1252_1_12272 s) (ec53842_1252_1_20803 ι ec_h0 k d s B) (ec53842_1252_1_21904 ι ec_h0 k d s B)) (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_5113 (ec53842_1252_1_19754 B) (ec53842_1252_1_20877 ι ec_h0 k d s B) (ec53842_1252_1_21839 ι ec_h0 k d s B))) (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_4452 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20754 ι ec_h0 k d s B) (ec53842_1252_1_21920 ι ec_h0 k d s B))

private theorem ec53842_1252_1_22649 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_10403 ec53842_1252_1_8503) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_22647 ι ec_h0 k d s B (ec53842_1252_1_20319 s B hB)

private theorem ec53842_1252_1_22660 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ (nat_lit 91750399)) ec53842_1252_1_10973) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_10973 Bool.false (nat_lit 91750399) (ec53842_1252_1_22649 ι ec_h0 k d s B hB)

private theorem ec53842_1252_1_22747 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) ec53842_1252_1_965) (Nat.add ec53842_1252_1_7935 ec53842_1252_1_7060) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21290 ι ec_h0 k d s B (ec53842_1252_1_11895 k) ec53842_1252_1_965 ec53842_1252_1_7935 ec53842_1252_1_7060 (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_2869 (ec53842_1252_1_11895 k) (ec53842_1252_1_20359 ι ec_h0 d s B) (ec53842_1252_1_21994 ι ec_h0 k d s B)) (ec53842_1252_1_22026 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23067 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_10493 ec53842_1252_1_10204) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_10493 ec53842_1252_1_10204 Bool.false Bool.false (ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_10467 Bool.false (nat_lit 91750399) (ec53842_1252_1_21287 ι ec_h0 k d s B ec53842_1252_1_331 ec53842_1252_1_618 ec53842_1252_1_8656 ec53842_1252_1_8804 (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_4986 ec53842_1252_1_331 (ec53842_1252_1_20869 ι ec_h0 k d s B) (ec53842_1252_1_21861 ι ec_h0 k d s B)) (ec53842_1252_1_21283 ι ec_h0 k d s B ec53842_1252_1_328 ec53842_1252_1_8768 (nat_lit 2) (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_5229 ec53842_1252_1_328 (ec53842_1252_1_20900 ι ec_h0 k d s B) (ec53842_1252_1_21818 ι ec_h0 k d s B))) ec53842_1252_1_924)) (ec53842_1252_1_22472 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23071 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_11309 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_11192 ec53842_1252_1_11309) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_11192 ec53842_1252_1_11309 Bool.false Bool.true (ec53842_1252_1_23067 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23075 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_11015 ec53842_1252_1_10426) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_22525 ι ec_h0 k d s B hB (ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_10401 Bool.false (nat_lit 180388626431999999) (ec53842_1252_1_21291 ι ec_h0 k d s B (ec53842_1252_1_11895 k) (ec53842_1252_1_11878 s) ec53842_1252_1_7931 ec53842_1252_1_9143 (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_2869 (ec53842_1252_1_11895 k) (ec53842_1252_1_20359 ι ec_h0 d s B) (ec53842_1252_1_21994 ι ec_h0 k d s B)) (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_6365 (ec53842_1252_1_11878 s) (ec53842_1252_1_21217 ι ec_h0 k d s B) (ec53842_1252_1_21563 ι ec_h0 k d s B)) (ec53842_1252_1_20120_s841 ι ec_h0 C c S k genericMarker d s hs)))

private theorem ec53842_1252_1_23081 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_11373 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_11355 ec53842_1252_1_11373) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_11355 ec53842_1252_1_11373 Bool.false Bool.true (ec53842_1252_1_23075 ι ec_h0 C c S k genericMarker d s hs B hB)

private theorem ec53842_1252_1_23117 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_8048 ec53842_1252_1_9711) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21285 ι ec_h0 k d s B (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) ec53842_1252_1_8048 ec53842_1252_1_9711 (ec53842_1252_1_21293 ι ec_h0 k d s B (ec53842_1252_1_12169 k) ec53842_1252_1_7983 (nat_lit 65536) (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_3058 (ec53842_1252_1_12169 k) (ec53842_1252_1_20418 ι ec_h0 k d s B) (ec53842_1252_1_21987 ι ec_h0 k d s B))) (ec53842_1252_1_22747 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23118 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_8048 ec53842_1252_1_9711) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) ↦ ec53842_1252_1_23117 ι ec_h0 k d s B (ec53842_1252_1_19982 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_23126 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ (nat_lit 180388626431999999)) ec53842_1252_1_10668) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) ↦ ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_10668 Bool.true (nat_lit 180388626431999999) (ec53842_1252_1_23118 ι ec_h0 C c S k genericMarker d s B)

private theorem ec53842_1252_1_23131 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_10984 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_10687 ec53842_1252_1_10984) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_10687 ec53842_1252_1_10984 Bool.true Bool.false (ec53842_1252_1_23126 ι ec_h0 C c S k genericMarker d s B)

private theorem ec53842_1252_1_23172 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_10080 ec53842_1252_1_10992) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_22516 ι ec_h0 k d s B hB (ec53842_1252_1_22548 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23336 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_10687 ec53842_1252_1_10984) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_23131 ι ec_h0 C c S k genericMarker d s B (ec53842_1252_1_22660 ι ec_h0 k d s B hB)

private theorem ec53842_1252_1_23389 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_11192 ec53842_1252_1_11309) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_23071 ι ec_h0 k d s B (ec53842_1252_1_23172 ι ec_h0 k d s B hB)

private theorem ec53842_1252_1_23391 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_11560 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_11520 ec53842_1252_1_11560) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_11520 ec53842_1252_1_11560 Bool.true Bool.true (ec53842_1252_1_23389 ι ec_h0 k d s B hB)

private theorem ec53842_1252_1_23432 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_11355 ec53842_1252_1_11373) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_23081 ι ec_h0 C c S k genericMarker d s hs B hB (ec53842_1252_1_23336 ι ec_h0 C c S k genericMarker d s B hB)

private theorem ec53842_1252_1_23526 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_11520 ec53842_1252_1_11560) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_23391 ι ec_h0 k d s B hB (ec53842_1252_1_23432 ι ec_h0 C c S k genericMarker d s hs B hB)

private theorem ec53842_1252_1_23527_s841_oai :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_11674 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_11655 ec53842_1252_1_11674) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_11655 ec53842_1252_1_11674 Bool.true Bool.true (ec53842_1252_1_23526 ι ec_h0 C c S k genericMarker d s hs B hB)

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23527_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23527_s841_oai
