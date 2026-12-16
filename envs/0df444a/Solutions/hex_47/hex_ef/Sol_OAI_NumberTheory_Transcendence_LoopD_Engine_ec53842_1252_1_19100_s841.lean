-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19100_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:13:02.719695+00:00
-- url     : https://prove2.me/submissions/10a5b310-3ede-42f0-a4ad-f113c09280d3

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
import Definitions.hex_5f.hex_ca.Def_OAIQ841OZ023
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_42.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s841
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
import Theorems.hex_d2.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_s841
import Theorems.hex_fb.hex_53.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_s841
import Theorems.hex_c1.hex_c2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_s841
import Theorems.hex_5d.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_s841
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_c9.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s841
import Theorems.hex_8b.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841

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

private theorem swell_pos (n : Nat) (x : ℝ) : 0 < swell n x ↔ 0 < x := by
  unfold swell; cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true]; try rfl
  · exact mul_pos_iff_of_pos_left (by positivity)

private theorem L_swell (b neg : Bool) (n : Nat) (x : ℝ) (hx : 0 < sgn neg x) :
    L b (swell n (sgn neg x)) = amount b n x := by
  have e : L b (sgn neg x) = L b x := by cases neg <;> simp [sgn, L_neg]
  unfold amount swell
  cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> try rfl
  · rw [L_mul (by positivity) hx.ne', e]
    push_cast
    simp [L_eq, Real.log_pow, mul_div_assoc, add_comm]

  · exact e
theorem compareLe (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) ≤ swell n (sgn sy y)) :
    amount b m x ≤ amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans_le h))]
  exact L_le h0 h

theorem compareEq (b : Bool) (x y : ℝ) (e : x = y) : L b x = L b y := e ▸ rfl

local infixl:65 " +ₗ " => RealTerm.add

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem logTwo : Scale (L true 2) 1 false 1 1 := by norm_num [Scale, sgn, L_eq, den]

theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

end Scale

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

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..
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

theorem natLe (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h
theorem natLt (a b : ℕ) (h : a < b) : (a : ℝ) < b ∧ RealTerm.add a 1 ≤ b := by
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [RealTerm.add]
  exact_mod_cast (show a + 1 ≤ b by omega)
theorem natNLe (a b : ℕ) (h : ¬a ≤ b) : (b : ℝ) < a ∧ RealTerm.add b 1 ≤ a :=
  natLt b a (lt_of_not_ge h)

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

private theorem ec53842_1252_1_333 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false

private theorem ec53842_1252_1_429 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec53842_1252_1_278 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec53842_1252_1_278

private theorem ec53842_1252_1_520 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  ec53842_1252_1_333 (nat_lit 0)

private theorem ec53842_1252_1_564 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) y) :=
  ec53842_1252_1_520 (nat_lit 0)

private theorem ec53842_1252_1_587 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 64) y) :=
  ec53842_1252_1_520 (nat_lit 64)

private theorem ec53842_1252_1_595 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec53842_1252_1_482 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec53842_1252_1_482

private theorem ec53842_1252_1_627 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  ec53842_1252_1_520 (nat_lit 1)

private theorem ec53842_1252_1_630 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 3) y) :=
  ec53842_1252_1_520 (nat_lit 3)

private theorem ec53842_1252_1_653 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s ec53842_1252_1_519 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_742 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_755 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_776 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec53842_1252_1_519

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

private theorem ec53842_1252_1_845 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_1252_1_519 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_850 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_976 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 → @LE.le Real Real.instLE ec53842_1252_1_576 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576

private theorem ec53842_1252_1_994 :
    ∀ (y : Real), @LE.le Real Real.instLE ec53842_1252_1_576 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_576 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.true ec53842_1252_1_576

private theorem ec53842_1252_1_1010 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_1252_1_744 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1057 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s ec53842_1252_1_744 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1061 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12582916) ec53842_1252_1_708 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1109 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1117 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_708 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1142 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1189 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1201 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_708 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1275 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1290 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec53842_1252_1_914 b → @LT.lt Real Real.instLT b c → @LT.lt Real Real.instLT ec53842_1252_1_914 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec53842_1252_1_914

private theorem ec53842_1252_1_1307 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s ec53842_1252_1_708 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1315 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923 → @LT.lt Real Real.instLT ec53842_1252_1_923 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923

private theorem ec53842_1252_1_1321 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_859 → @LE.le Real Real.instLE ec53842_1252_1_859 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_859

private theorem ec53842_1252_1_1414 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_1221) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1221 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1221 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 20) ec53842_1252_1_1221

private theorem ec53842_1252_1_1439 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_1221) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 20) ec53842_1252_1_1221

private theorem ec53842_1252_1_1444 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_1181) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec53842_1252_1_1181 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 16) ec53842_1252_1_1181

private theorem ec53842_1252_1_1472 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_1181), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 s ec53842_1252_1_1181 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 16) ec53842_1252_1_1181

private theorem ec53842_1252_1_1475 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_1181) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 16) ec53842_1252_1_1181

private theorem ec53842_1252_1_1530 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) ec53842_1252_1_1066) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1066 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 8388872) ec53842_1252_1_1066

private theorem ec53842_1252_1_1556 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_1181) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1181 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 16) ec53842_1252_1_1181

private theorem ec53842_1252_1_1568 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_1221) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1221 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1221 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20) ec53842_1252_1_1221 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1221 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 20) ec53842_1252_1_1221

private theorem ec53842_1252_1_1590 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_1221) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1221 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1221 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 20) ec53842_1252_1_1221

private theorem ec53842_1252_1_1592 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) ec53842_1252_1_1066) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 8388872) ec53842_1252_1_1066 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 8388872) ec53842_1252_1_1066

private theorem ec53842_1252_1_1635 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_1181) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1181 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 16) ec53842_1252_1_1181

private theorem ec53842_1252_1_1665 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_1221), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 s ec53842_1252_1_1221 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 20) ec53842_1252_1_1221

private theorem ec53842_1252_1_1675 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) ec53842_1252_1_1066) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1066 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8388872) ec53842_1252_1_1066

private theorem ec53842_1252_1_1704 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) ec53842_1252_1_1066), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 s ec53842_1252_1_1066 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8388872) ec53842_1252_1_1066

private theorem ec53842_1252_1_1758 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) ec53842_1252_1_1066) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 8388872) ec53842_1252_1_1066

private theorem ec53842_1252_1_1799 :
    ∀ (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) y) :=
  ec53842_1252_1_564 ec53842_1252_1_576

private theorem ec53842_1252_1_1806 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_859 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_859 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.true)

private theorem ec53842_1252_1_1812 :
    ∀ (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) y) :=
  ec53842_1252_1_333 (nat_lit 1) (nat_lit 0) ec53842_1252_1_576

private theorem ec53842_1252_1_1813 :
    @LE.le Real Real.instLE ec53842_1252_1_859 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_1252_1_859 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.true)

private theorem ec53842_1252_1_2929 :
    @Eq Real ec53842_1252_1_923 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec53842_1252_1_923 ec53842_1252_1_576 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec53842_1252_1_482)

private theorem ec53842_1252_1_3890 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_1252_1_2622) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec53842_1252_1_576)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_1252_1_2622 ec53842_1252_1_576 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec53842_1252_1_3977 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_1252_1_2752) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec53842_1252_1_576)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_1252_1_2752 ec53842_1252_1_576 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec53842_1252_1_4053 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_923 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2929

private theorem ec53842_1252_1_4869 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 d) :=
  ec53842_1252_1_742 ec53842_1252_1_4322

private theorem ec53842_1252_1_4879 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322 ec53842_1252_1_519 ec53842_1252_1_4322 :=
  ec53842_1252_1_653 ec53842_1252_1_4322

private theorem ec53842_1252_1_4883 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 d) :=
  ec53842_1252_1_776 ec53842_1252_1_4322

private theorem ec53842_1252_1_4943 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4884 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_1252_1_4884

private theorem ec53842_1252_1_4945 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4884 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4884 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4884 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_4884

private theorem ec53842_1252_1_5744 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @LE.le Real Real.instLE (ec53842_1252_1_5645 ι ec_h0 C c) (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec53842_1252_1_5645 ι ec_h0 C c)

private theorem ec53842_1252_1_5769 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec53842_1252_1_5645 ι ec_h0 C c) → @LE.le Real Real.instLE x (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec53842_1252_1_5645 ι ec_h0 C c)

private theorem ec53842_1252_1_5771 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec53842_1252_1_5645 ι ec_h0 C c) → @LE.le Real Real.instLE y (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec53842_1252_1_5645 ι ec_h0 C c)

private theorem ec53842_1252_1_5805 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec53842_1252_1_5645 ι ec_h0 C c) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec53842_1252_1_5645 ι ec_h0 C c)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec53842_1252_1_5645 ι ec_h0 C c)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec53842_1252_1_5645 ι ec_h0 C c) (nat_lit 1048576)

private theorem ec53842_1252_1_5807 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_5645 ι ec_h0 C c) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_5645 ι ec_h0 C c) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.true (ec53842_1252_1_5645 ι ec_h0 C c)

private theorem ec53842_1252_1_5847 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_5645 ι ec_h0 C c) n x → @LT.lt Real Real.instLT (ec53842_1252_1_5645 ι ec_h0 C c) x :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.true (ec53842_1252_1_5645 ι ec_h0 C c)

private theorem ec53842_1252_1_5857 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_5645 ι ec_h0 C c) → @LT.lt Real Real.instLT (ec53842_1252_1_5645 ι ec_h0 C c) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_5645 ι ec_h0 C c)

private theorem ec53842_1252_1_6107 :
    @LE.le Real Real.instLE ec53842_1252_1_958 ec53842_1252_1_2622 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_2622 ec53842_1252_1_958 ec53842_1252_1_3890

private theorem ec53842_1252_1_6147 :
    @LE.le Real Real.instLE ec53842_1252_1_2752 ec53842_1252_1_576 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_1252_1_2752 ec53842_1252_1_576 ec53842_1252_1_3977

private theorem ec53842_1252_1_6167 :
    @LE.le Real Real.instLE ec53842_1252_1_576 ec53842_1252_1_2752 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_2752 ec53842_1252_1_576 ec53842_1252_1_3977

private theorem ec53842_1252_1_7107 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_6656 ι ec_h0 C c) ec53842_1252_1_378 (ec53842_1252_1_6656 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_803 (ec53842_1252_1_6656 ι ec_h0 C c)

private theorem ec53842_1252_1_7118 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_6656 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_6656 ι ec_h0 C c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_755 (ec53842_1252_1_6656 ι ec_h0 C c)

private theorem ec53842_1252_1_7130 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_6656 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_6656 ι ec_h0 C c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_789 (ec53842_1252_1_6656 ι ec_h0 C c)

private theorem ec53842_1252_1_7811 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2752 :=
  ec53842_1252_1_976 ec53842_1252_1_2752 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 ec53842_1252_1_6167

private theorem ec53842_1252_1_8302 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_708 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_1117 (ec53842_1252_1_8014 ι ec_h0 C c)

private theorem ec53842_1252_1_8306 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) d t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_1109 (ec53842_1252_1_8014 ι ec_h0 C c)

private theorem ec53842_1252_1_8315 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_708 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_1201 (ec53842_1252_1_8014 ι ec_h0 C c)

private theorem ec53842_1252_1_8316 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_1307 (ec53842_1252_1_8014 ι ec_h0 C c)

private theorem ec53842_1252_1_8343 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8317 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8317 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_8317 ι ec_h0 C c)

private theorem ec53842_1252_1_8347 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8317 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8317 ι ec_h0 C c) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_8317 ι ec_h0 C c) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_8317 ι ec_h0 C c)

private theorem ec53842_1252_1_8685 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_2622) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 ec53842_1252_1_62) :=
  ec53842_1252_1_4883 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_8699 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322 ec53842_1252_1_62 ec53842_1252_1_1686 :=
  ec53842_1252_1_850 ec53842_1252_1_4322 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_8717 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) ec53842_1252_1_2622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 ec53842_1252_1_62) :=
  ec53842_1252_1_4869 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_9536 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @LE.le Real Real.instLE ec53842_1252_1_3781 (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_5769 ι ec_h0 C c ec53842_1252_1_3781 (ec53842_1252_1_2910 ι ec_h0 C c) (ec53842_1252_1_5744 ι ec_h0 C c)

private theorem ec53842_1252_1_9539 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @LE.le Real Real.instLE (ec53842_1252_1_2910 ι ec_h0 C c) (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_5771 ι ec_h0 C c ec53842_1252_1_3781 (ec53842_1252_1_2910 ι ec_h0 C c) (ec53842_1252_1_5744 ι ec_h0 C c)

private theorem ec53842_1252_1_10307 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_6656 ι ec_h0 C c) ec53842_1252_1_85 ec53842_1252_1_1697 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_826 (ec53842_1252_1_6656 ι ec_h0 C c) ec53842_1252_1_85 (ec53842_1252_1_5645 ι ec_h0 C c) ec53842_1252_1_1697 (ec53842_1252_1_7107 ι ec_h0 C c)

private theorem ec53842_1252_1_10368 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4884 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53842_1252_1_576)) (Nat.mul (nat_lit 2) ec53842_1252_1_795) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_4884 ec53842_1252_1_576 ec53842_1252_1_795 (nat_lit 2) (ec53842_1252_1_4883 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_1252_1_8699)

private theorem ec53842_1252_1_10449 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @LE.le Real Real.instLE (ec53842_1252_1_2019 C c) (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_5771 ι ec_h0 C c (ec53842_1252_1_870 ι ec_h0) (ec53842_1252_1_2019 C c) (ec53842_1252_1_9539 ι ec_h0 C c)

private theorem ec53842_1252_1_10815 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec53842_1252_1_558 ι ec_h0)) (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ (ec53842_1252_1_5805 ι ec_h0 C c (ec53842_1252_1_558 ι ec_h0) (ec53842_1252_1_5769 ι ec_h0 C c (ec53842_1252_1_870 ι ec_h0) (ec53842_1252_1_2019 C c) (ec53842_1252_1_9539 ι ec_h0 C c))).1

private theorem ec53842_1252_1_10837 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) ec53842_1252_1_346 ec53842_1252_1_4299 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_8306 ι ec_h0 C c ec53842_1252_1_346 (ec53842_1252_1_5645 ι ec_h0 C c) ec53842_1252_1_4299 (ec53842_1252_1_8316 ι ec_h0 C c)

private theorem ec53842_1252_1_10920 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4884 (Nat.mul (Nat.succ (nat_lit 1)) ec53842_1252_1_1124) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_4884 ec53842_1252_1_1124 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_4884 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_697 ec53842_1252_1_4943 (ec53842_1252_1_4869 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_1252_1_8699) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_1252_1_11179 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) ec53842_1252_1_30 ec53842_1252_1_1371 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_8306 ι ec_h0 C c ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 (ec53842_1252_1_10837 ι ec_h0 C c)

private theorem ec53842_1252_1_11554 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622 :=
  ec53842_1252_1_845 ec53842_1252_1_4322 ec53842_1252_1_3984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622 (nat_lit 0) ec53842_1252_1_1298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_1252_1_4884) ec53842_1252_1_8685 (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_4945 ec53842_1252_1_1800 ec53842_1252_1_2653 Bool.true Bool.false ec53842_1252_1_10920 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_1252_1_4884 ec53842_1252_1_958 ec53842_1252_1_2622 ec53842_1252_1_1025 ec53842_1252_1_1018 ec53842_1252_1_10368 ec53842_1252_1_8717 ec53842_1252_1_3890))

private theorem ec53842_1252_1_11659 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_5645 ι ec_h0 C c) (ec53842_1252_1_794 (ec53842_1252_1_6656 ι ec_h0 C c) ec53842_1252_1_3986 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_5645 ι ec_h0 C c) (nat_lit 0) ec53842_1252_1_1162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_7114 ι ec_h0 C c)) (ec53842_1252_1_7118 ι ec_h0 C c ec53842_1252_1_85 (ec53842_1252_1_5645 ι ec_h0 C c) ec53842_1252_1_1697 (ec53842_1252_1_7107 ι ec_h0 C c)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_7114 ι ec_h0 C c) ec53842_1252_1_1808 ec53842_1252_1_2577 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_7114 ι ec_h0 C c) ec53842_1252_1_1071 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_7114 ι ec_h0 C c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_7114 ι ec_h0 C c)) (ec53842_1252_1_7130 ι ec_h0 C c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec53842_1252_1_10307 ι ec_h0 C c)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_7114 ι ec_h0 C c) ec53842_1252_1_965 (ec53842_1252_1_5645 ι ec_h0 C c) ec53842_1252_1_1274 ec53842_1252_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_7114 ι ec_h0 C c) ec53842_1252_1_576 ec53842_1252_1_749 (nat_lit 1048576) (ec53842_1252_1_7118 ι ec_h0 C c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec53842_1252_1_10307 ι ec_h0 C c))) (ec53842_1252_1_7130 ι ec_h0 C c ec53842_1252_1_85 (ec53842_1252_1_5645 ι ec_h0 C c) ec53842_1252_1_1697 (ec53842_1252_1_7107 ι ec_h0 C c)) (ec53842_1252_1_5805 ι ec_h0 C c ec53842_1252_1_576 (ec53842_1252_1_5769 ι ec_h0 C c ec53842_1252_1_960 ec53842_1252_1_2835 (ec53842_1252_1_9536 ι ec_h0 C c))).1)))

private theorem ec53842_1252_1_11745 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5101 S) (ec53842_1252_1_5501 S)) (ec53842_1252_1_430 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c))) (ec53842_1252_1_541 (ec53842_1252_1_430 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) (ec53842_1252_1_239 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) Nat ec53842_1252_1_278 (fun (x : Nat) ↦ x) ec53842_1252_1_522)) ec53842_1252_1_7647)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_7666 (ec53842_1252_1_430 (ec53842_1252_1_5131 c) (ec53842_1252_1_5572 c))) ec53842_1252_1_9866)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_9866 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6157 ι ec_h0 C) (ec53842_1252_1_6527 ι ec_h0 C)) (ec53842_1252_1_430 (ec53842_1252_1_5277 ι ec_h0) (ec53842_1252_1_5719 ι ec_h0)))) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5268 ι ec_h0) (ec53842_1252_1_5627 ι ec_h0)) (ec53842_1252_1_430 ec53842_1252_1_3007 ec53842_1252_1_3663)) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5223 ι ec_h0) (ec53842_1252_1_5632 ι ec_h0)) ec53842_1252_1_7666)))) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ genericMarker.1.2.1.1

private theorem ec53842_1252_1_11764 :
    ∀ (C d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) d C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast d) (@Nat.cast Real Real.instNatCast C)) :=
  fun (C d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add d C

private theorem ec53842_1252_1_11771 :
    ∀ (d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) d ec53842_1252_1_513)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast d) (@Nat.cast Real Real.instNatCast ec53842_1252_1_513)) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add d ec53842_1252_1_513

private theorem ec53842_1252_1_11799 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5101 S) (ec53842_1252_1_5501 S)) (ec53842_1252_1_430 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c))) (ec53842_1252_1_541 (ec53842_1252_1_430 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) (ec53842_1252_1_239 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) Nat ec53842_1252_1_278 (fun (x : Nat) ↦ x) ec53842_1252_1_522)) ec53842_1252_1_7647)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_7666 (ec53842_1252_1_430 (ec53842_1252_1_5131 c) (ec53842_1252_1_5572 c))) ec53842_1252_1_9866)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11745 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11848 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5101 S) (ec53842_1252_1_5501 S)) (ec53842_1252_1_430 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c))) (ec53842_1252_1_541 (ec53842_1252_1_430 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) (ec53842_1252_1_239 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) Nat ec53842_1252_1_278 (fun (x : Nat) ↦ x) ec53842_1252_1_522)) ec53842_1252_1_7647)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11799 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11918 :
    ∀ (s : Nat) (y : Real), @LT.lt Real Real.instLT (ec53842_1252_1_239 s) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.true (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11941 :
    ∀ (d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11778 d)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11778 d)) :=
  fun (d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_11778 d)).2

private theorem ec53842_1252_1_11943 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5101 S) (ec53842_1252_1_5501 S)) (ec53842_1252_1_430 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c))) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11848 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11945 :
    ∀ (d : Nat), @LE.le Real Real.instLE ec53842_1252_1_576 (ec53842_1252_1_11873 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_576 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11873 d)) :=
  fun (d : Nat) ↦ ec53842_1252_1_994 (ec53842_1252_1_11873 d)

private theorem ec53842_1252_1_11947 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_11659 ι ec_h0 C c

private theorem ec53842_1252_1_11949 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_708 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_8302 ι ec_h0 C c

private theorem ec53842_1252_1_11950 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_8316 ι ec_h0 C c

private theorem ec53842_1252_1_11956 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_5645 ι ec_h0 C c) → @LT.lt Real Real.instLT (ec53842_1252_1_5645 ι ec_h0 C c) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_5857 ι ec_h0 C c

private theorem ec53842_1252_1_11969 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_5645 ι ec_h0 C c) n x → @LT.lt Real Real.instLT (ec53842_1252_1_5645 ι ec_h0 C c) x :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_5847 ι ec_h0 C c

private theorem ec53842_1252_1_11980 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @LE.le Real Real.instLE (ec53842_1252_1_2019 C c) (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_10449 ι ec_h0 C c

private theorem ec53842_1252_1_12003 :
    ∀ (k d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec53842_1252_1_11778 d) k)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11778 d)) k) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_1252_1_11778 d) k

private theorem ec53842_1252_1_12005 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec53842_1252_1_5645 ι ec_h0 C c) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec53842_1252_1_5645 ι ec_h0 C c)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec53842_1252_1_5645 ι ec_h0 C c)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_5805 ι ec_h0 C c

private theorem ec53842_1252_1_12011 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec53842_1252_1_5645 ι ec_h0 C c) → @LE.le Real Real.instLE y (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_5771 ι ec_h0 C c

private theorem ec53842_1252_1_12013 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8317 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8317 ι ec_h0 C c) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_8317 ι ec_h0 C c) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_8347 ι ec_h0 C c

private theorem ec53842_1252_1_12017 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) ec53842_1252_1_30 ec53842_1252_1_1371 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_11179 ι ec_h0 C c

private theorem ec53842_1252_1_12019 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_708 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_8315 ι ec_h0 C c

private theorem ec53842_1252_1_12024 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8317 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8317 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_8343 ι ec_h0 C c

private theorem ec53842_1252_1_12033 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_5645 ι ec_h0 C c) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_5645 ι ec_h0 C c) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_5807 ι ec_h0 C c

private theorem ec53842_1252_1_12034 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8014 ι ec_h0 C c) ec53842_1252_1_346 ec53842_1252_1_4299 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_10837 ι ec_h0 C c

private theorem ec53842_1252_1_12046 :
    ∀ (C c d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_11782 C d) c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11782 C d)) (@Nat.cast Real Real.instNatCast c)) :=
  fun (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_1252_1_11782 C d) c

private theorem ec53842_1252_1_12048 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec53842_1252_1_558 ι ec_h0)) (ec53842_1252_1_5645 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c : Nat) ↦ ec53842_1252_1_10815 ι ec_h0 C c

private theorem ec53842_1252_1_12167 :
    ∀ (d : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_11873 d))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_11873 d)) :=
  fun (d : Nat) ↦ ec53842_1252_1_1812 (ec53842_1252_1_11873 d) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_1252_1_12186 :
    ∀ (k : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11842 k) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11842 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11842 k)

private theorem ec53842_1252_1_12234 :
    ∀ (C c d : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11976 C c d)) :=
  fun (C c d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_11976 C c d)).1

private theorem ec53842_1252_1_12300 :
    ∀ (k : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11842 k) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11842 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11842 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.true (ec53842_1252_1_11842 k)).2.1

private theorem ec53842_1252_1_12335 :
    ∀ (k d : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11873 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast k) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11873 d)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11873 d) → @LE.le Real Real.instLE (ec53842_1252_1_11873 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast k) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (k d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.true (ec53842_1252_1_11873 d) k).2

private theorem ec53842_1252_1_12345 :
    ∀ (k : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12130 k) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12130 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12130 k)

private theorem ec53842_1252_1_12356 :
    ∀ (k : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12130 k)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12130 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_12130 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 64) ec53842_1252_1_576) :=
  fun (k : Nat) ↦ ec53842_1252_1_587 (ec53842_1252_1_12130 k) ec53842_1252_1_576

private theorem ec53842_1252_1_12362 :
    ∀ (k : Nat), (@LE.le Real Real.instLE (ec53842_1252_1_12130 k) ec53842_1252_1_945 → False) → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12130 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_12130 k) ec53842_1252_1_945

private theorem ec53842_1252_1_12385 :
    ∀ (k d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11998 k d)) (@Nat.cast Real Real.instNatCast s) :=
  fun (k d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec53842_1252_1_11998 k d) s hs

private theorem ec53842_1252_1_12387 :
    ∀ (k d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11873 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k) :=
  fun (k d : Nat) ↦ (ec53842_1252_1_12335 k d).1

private theorem ec53842_1252_1_12405 :
    ∀ (d : Nat), @LE.le Real Real.instLE ec53842_1252_1_859 (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12212 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1321 (ec53842_1252_1_12212 d) ec53842_1252_1_1806

private theorem ec53842_1252_1_12427 :
    ∀ (d : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12212 d))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_12212 d)) :=
  fun (d : Nat) ↦ ec53842_1252_1_1799 (ec53842_1252_1_12212 d) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_1252_1_12473 :
    ∀ (k d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast k) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11873 d))) :=
  fun (k d : Nat) ↦ (ec53842_1252_1_12335 k d).2.1

private theorem ec53842_1252_1_12479 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1181 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1635 (ec53842_1252_1_12431 d)

private theorem ec53842_1252_1_12482 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1181 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1556 (ec53842_1252_1_12431 d)

private theorem ec53842_1252_1_12483 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12404 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12404 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_12404 d)

private theorem ec53842_1252_1_12499 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d) d_1 t :=
  fun (d : Nat) ↦ ec53842_1252_1_1475 (ec53842_1252_1_12431 d)

private theorem ec53842_1252_1_12511 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12404 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12404 d) d_1 t :=
  fun (d : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_12404 d)

private theorem ec53842_1252_1_12519 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12404 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12404 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_12404 d)

private theorem ec53842_1252_1_12525 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12404 d) ec53842_1252_1_744 (ec53842_1252_1_12404 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_12404 d)

private theorem ec53842_1252_1_12539 :
    ∀ (k : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12130 k) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12130 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12130 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.true (ec53842_1252_1_12130 k)).2.1

private theorem ec53842_1252_1_12552 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_11976 C c d) (ec53842_1252_1_11790 ι ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11976 C c d)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11790 ι ec_h0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_1252_1_11976 C c d) (ec53842_1252_1_11790 ι ec_h0)

private theorem ec53842_1252_1_12560 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d) ec53842_1252_1_1181 (ec53842_1252_1_12431 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1472 (ec53842_1252_1_12431 d)

private theorem ec53842_1252_1_12615 :
    ∀ (k d : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LT.lt Real Real.instLT (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d)))))))))))))) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.true (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)

private theorem ec53842_1252_1_12627 :
    ∀ (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12491 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12491 d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12491 d) (Nat.add k l) Bool.false :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12491 d)

private theorem ec53842_1252_1_12641 :
    ∀ (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12564 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12564 d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) (Nat.add k l) Bool.false :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12564 d)

private theorem ec53842_1252_1_12657 :
    ∀ (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12491 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12491 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12491 d) (Nat.add k l) (Bool.or s t) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12491 d)

private theorem ec53842_1252_1_12660 :
    ∀ (k d s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12077 k d) → @LE.le Real Real.instLE (ec53842_1252_1_12077 k d) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 s) :=
  fun (k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12077 k d) (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_12673 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12491 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_12491 d)

private theorem ec53842_1252_1_12678 :
    ∀ (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) (Nat.add k l) (Bool.or s t) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12564 d)

private theorem ec53842_1252_1_12691 :
    ∀ (k d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) :=
  fun (k d : Nat) ↦ (ec53842_1252_1_12615 k d).1

private theorem ec53842_1252_1_12692 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12546 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_12546 ι ec_h0 C c d)).1

private theorem ec53842_1252_1_12715 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_1704 (ec53842_1252_1_12607 k)

private theorem ec53842_1252_1_12716 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) d t :=
  fun (k : Nat) ↦ ec53842_1252_1_1758 (ec53842_1252_1_12607 k)

private theorem ec53842_1252_1_12717 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12593 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12593 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1221 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1590 (ec53842_1252_1_12593 d)

private theorem ec53842_1252_1_12770 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12593 d) ec53842_1252_1_1221 (ec53842_1252_1_12593 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1665 (ec53842_1252_1_12593 d)

private theorem ec53842_1252_1_12772 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1066 d) :=
  fun (k : Nat) ↦ ec53842_1252_1_1530 (ec53842_1252_1_12607 k)

private theorem ec53842_1252_1_12781 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12593 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12593 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1221 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1414 (ec53842_1252_1_12593 d)

private theorem ec53842_1252_1_12790 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1066 d) :=
  fun (k : Nat) ↦ ec53842_1252_1_1675 (ec53842_1252_1_12607 k)

private theorem ec53842_1252_1_12793 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12593 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12593 d) d_1 t :=
  fun (d : Nat) ↦ ec53842_1252_1_1439 (ec53842_1252_1_12593 d)

private theorem ec53842_1252_1_12817 :
    ∀ (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12736 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12736 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12736 d) (Nat.add k l) (Bool.or s t) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12736 d)

private theorem ec53842_1252_1_12820 :
    ∀ (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12736 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12736 d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12736 d) (Nat.add k l) Bool.false :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12736 d)

private theorem ec53842_1252_1_12829 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d) ec53842_1252_1_744 (ec53842_1252_1_12807 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_12807 d)

private theorem ec53842_1252_1_12839 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_12807 d)

private theorem ec53842_1252_1_12843 :
    ∀ (k : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12785 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12785 k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.add k_1 l) Bool.true :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_12785 k)

private theorem ec53842_1252_1_12861 :
    ∀ (k d : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12481 k d) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12481 k d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12481 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.true (ec53842_1252_1_12481 k d)).2.1

private theorem ec53842_1252_1_12864 :
    ∀ (k k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12785 k)

private theorem ec53842_1252_1_12869 :
    ∀ (k k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_12785 k)

private theorem ec53842_1252_1_12870 :
    ∀ (k d : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d)))))))))) :=
  fun (k d : Nat) ↦ (ec53842_1252_1_12615 k d).2.2.2.2

private theorem ec53842_1252_1_12877 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_12807 d)

private theorem ec53842_1252_1_12879 :
    ∀ (k : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12785 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12785 k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.add k_1 l) Bool.false :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12785 k)

private theorem ec53842_1252_1_12888 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d) d_1 t :=
  fun (d : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_12807 d)

private theorem ec53842_1252_1_12897 :
    ∀ (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12848 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12848 d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12848 d) (Nat.add k l) Bool.false :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12848 d)

private theorem ec53842_1252_1_12967 :
    ∀ (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12848 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12848 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12848 d) (Nat.add k l) (Bool.or s t) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12848 d)

private theorem ec53842_1252_1_12970 :
    ∀ (d : Nat) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) ec53842_1252_1_3405 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) ec53842_1252_1_5411 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) (Nat.add ec53842_1252_1_3405 ec53842_1252_1_5411) (Bool.or Bool.false t) :=
  fun (d : Nat) ↦ ec53842_1252_1_12678 d ec53842_1252_1_3405 ec53842_1252_1_5411 Bool.false

private theorem ec53842_1252_1_12977 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12848 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_12848 d)

private theorem ec53842_1252_1_12979 :
    ∀ (d : Nat) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) ec53842_1252_1_2224 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) ec53842_1252_1_7158 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) (Nat.add ec53842_1252_1_2224 ec53842_1252_1_7158) (Bool.or Bool.false t) :=
  fun (d : Nat) ↦ ec53842_1252_1_12678 d ec53842_1252_1_2224 ec53842_1252_1_7158 Bool.false

private theorem ec53842_1252_1_12981 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12848 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_12848 d)

private theorem ec53842_1252_1_13003 :
    ∀ (k d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12116 k d) → @LE.le Real Real.instLE (ec53842_1252_1_12116 k d) (ec53842_1252_1_12077 k d) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12077 k d) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12116 k d) (ec53842_1252_1_12077 k d)

private theorem ec53842_1252_1_13182 :
    ∀ (k d : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) :=
  fun (k d : Nat) ↦ (ec53842_1252_1_12870 k d).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules k).1

private theorem ec53842_1252_1_13188 :
    ∀ (k d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d))) :=
  fun (k d : Nat) ↦ (ec53842_1252_1_12870 k d).2.2.2.2.2.2.1

private theorem ec53842_1252_1_13227 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) ec53842_1252_1_3864 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) ec53842_1252_1_2343 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.add ec53842_1252_1_3864 ec53842_1252_1_2343) (Bool.or Bool.true Bool.true) :=
  fun (k : Nat) ↦ ec53842_1252_1_12864 k ec53842_1252_1_3864 ec53842_1252_1_2343 Bool.true Bool.true

private theorem ec53842_1252_1_13319 :
    ∀ (k d : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12116 k d) (ec53842_1252_1_12077 k d) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_1252_1_12077 k d) (ec53842_1252_1_12116 k d) (ec53842_1252_1_12003 k d)

private theorem ec53842_1252_1_13329 :
    ∀ (k d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12077 k d) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12077 k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 s)) :=
  fun (k d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.true (ec53842_1252_1_12077 k d) (ec53842_1252_1_239 s) (ec53842_1252_1_12385 k d s hs)

private theorem ec53842_1252_1_13331 :
    ∀ (k : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12130 k) ec53842_1252_1_945 → @LE.le Real Real.instLE (ec53842_1252_1_12400 k) ec53842_1252_1_3983) → @LT.lt Real Real.instLT ec53842_1252_1_3983 (ec53842_1252_1_12400 k) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12130 k) ec53842_1252_1_945 → False :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12130 k) ec53842_1252_1_945) (ec53842_1252_1_12400 k) ec53842_1252_1_3983

private theorem ec53842_1252_1_13404 :
    ∀ (k d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12077 k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12116 k d)) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_1252_1_12077 k d) (ec53842_1252_1_12116 k d) (ec53842_1252_1_12003 k d)

private theorem ec53842_1252_1_13474 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_12546 ι ec_h0 C c d) (ec53842_1252_1_12669 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12546 ι ec_h0 C c d)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_1252_1_12546 ι ec_h0 C c d) (ec53842_1252_1_12669 ι ec_h0 d)

private theorem ec53842_1252_1_13540 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec53842_1252_1_13420 ι ec_h0 C c d) ec53842_1252_1_354)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_13420 ι ec_h0 C c d)) ec53842_1252_1_354) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_1252_1_13420 ι ec_h0 C c d) ec53842_1252_1_354

private theorem ec53842_1252_1_13555 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_13535 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_627 (ec53842_1252_1_13535 ι ec_h0 C c d)

private theorem ec53842_1252_1_13687 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ec53842_1252_1_5896 ι ec_h0 C c (ec53842_1252_1_239 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ @id (ec53842_1252_1_5896 ι ec_h0 C c (ec53842_1252_1_239 k)) (@ec53842_1252_1_429 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c) k (ec53842_1252_1_11943 ι ec_h0 C c S k genericMarker).2)

private theorem ec53842_1252_1_13710 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12212 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1181 ec53842_1252_1_647) :=
  fun (d : Nat) ↦ ec53842_1252_1_12482 d ec53842_1252_1_647 (ec53842_1252_1_12212 d) ec53842_1252_1_5596 (ec53842_1252_1_12560 d)

private theorem ec53842_1252_1_13720 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12404 d) ec53842_1252_1_519 ec53842_1252_1_4563 :=
  fun (d : Nat) ↦ ec53842_1252_1_12511 d ec53842_1252_1_519 (ec53842_1252_1_12212 d) ec53842_1252_1_4563 (ec53842_1252_1_12525 d)

private theorem ec53842_1252_1_13734 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d) ec53842_1252_1_647 ec53842_1252_1_5596 :=
  fun (d : Nat) ↦ ec53842_1252_1_12499 d ec53842_1252_1_647 (ec53842_1252_1_12212 d) ec53842_1252_1_5596 (ec53842_1252_1_12560 d)

private theorem ec53842_1252_1_13753 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d)) (ec53842_1252_1_12212 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1181 ec53842_1252_1_647) :=
  fun (d : Nat) ↦ ec53842_1252_1_12479 d ec53842_1252_1_647 (ec53842_1252_1_12212 d) ec53842_1252_1_5596 (ec53842_1252_1_12560 d)

private theorem ec53842_1252_1_13794 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13535 ι ec_h0 C c d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13535 ι ec_h0 C c d)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13535 ι ec_h0 C c d) → @LE.le Real Real.instLE (ec53842_1252_1_13535 ι ec_h0 C c d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.true (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_1252_1_13831 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_595 (ec53842_1252_1_12669 ι ec_h0 d) (@Fintype.card_pos (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) (ec53842_1252_1_12227 ι ec_h0 d) (@instNonemptyOfInhabited (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instInhabited ι d)))

private theorem ec53842_1252_1_13836 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ (ec53842_1252_1_13831 ι ec_h0 d).1

private theorem ec53842_1252_1_13838 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13535 ι ec_h0 C c d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ (ec53842_1252_1_13794 ι ec_h0 C c d).2.1

private theorem ec53842_1252_1_13944 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12593 d) ec53842_1252_1_769 (ec53842_1252_1_12315 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12793 d ec53842_1252_1_769 (ec53842_1252_1_239 d) (ec53842_1252_1_12315 d) (ec53842_1252_1_12770 d)

private theorem ec53842_1252_1_13948 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) ec53842_1252_1_698 ec53842_1252_1_5611 :=
  fun (k : Nat) ↦ ec53842_1252_1_12716 k ec53842_1252_1_698 (ec53842_1252_1_12400 k) ec53842_1252_1_5611 (ec53842_1252_1_12715 k)

private theorem ec53842_1252_1_13977 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_5645 ι ec_h0 C c) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12033 ι ec_h0 C c (nat_lit 2) (ec53842_1252_1_239 k) (ec53842_1252_1_13687 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_14038 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d)) (ec53842_1252_1_239 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 ec53842_1252_1_519) :=
  fun (d : Nat) ↦ ec53842_1252_1_12839 d ec53842_1252_1_519 (ec53842_1252_1_239 d) (ec53842_1252_1_12437 d) (ec53842_1252_1_12829 d)

private theorem ec53842_1252_1_14067 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d) ec53842_1252_1_519 (ec53842_1252_1_12437 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12888 d ec53842_1252_1_519 (ec53842_1252_1_239 d) (ec53842_1252_1_12437 d) (ec53842_1252_1_12829 d)

private theorem ec53842_1252_1_14094 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_653 (ec53842_1252_1_14046 ι ec_h0 C c d)

private theorem ec53842_1252_1_14097 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_742 (ec53842_1252_1_14046 ι ec_h0 C c d)

private theorem ec53842_1252_1_14106 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_776 (ec53842_1252_1_14046 ι ec_h0 C c d)

private theorem ec53842_1252_1_14137 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12404 d) ec53842_1252_1_62 ec53842_1252_1_2058 :=
  fun (d : Nat) ↦ ec53842_1252_1_12511 d ec53842_1252_1_62 ec53842_1252_1_2752 ec53842_1252_1_2058 (ec53842_1252_1_13720 d)

private theorem ec53842_1252_1_14146 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d) ec53842_1252_1_464 ec53842_1252_1_3104 :=
  fun (d : Nat) ↦ ec53842_1252_1_12499 d ec53842_1252_1_464 ec53842_1252_1_2752 ec53842_1252_1_3104 (ec53842_1252_1_13734 d)

private theorem ec53842_1252_1_14214 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12705 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1315 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_4053 (ec53842_1252_1_13836 ι ec_h0 d)

private theorem ec53842_1252_1_14244 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_5645 ι ec_h0 C c) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11842 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12033 ι ec_h0 C c (nat_lit 1) (ec53842_1252_1_11842 k) (ec53842_1252_1_13977 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_14249 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (ec53842_1252_1_5645 ι ec_h0 C c) (ec53842_1252_1_11842 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_11969 ι ec_h0 C c (nat_lit 2) (ec53842_1252_1_11842 k) (ec53842_1252_1_13977 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_14328 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) ec53842_1252_1_493 ec53842_1252_1_3128 :=
  fun (k : Nat) ↦ ec53842_1252_1_12716 k ec53842_1252_1_493 ec53842_1252_1_2752 ec53842_1252_1_3128 (ec53842_1252_1_13948 k)

private theorem ec53842_1252_1_14407 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14371 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14371 ι ec_h0 C c d) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_14371 ι ec_h0 C c d)

private theorem ec53842_1252_1_14414 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14371 ι ec_h0 C c d) ec53842_1252_1_744 (ec53842_1252_1_14371 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_14371 ι ec_h0 C c d)

private theorem ec53842_1252_1_14421 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14371 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14371 ι ec_h0 C c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_14371 ι ec_h0 C c d)

private theorem ec53842_1252_1_14426 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14371 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14371 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_14371 ι ec_h0 C c d)

private theorem ec53842_1252_1_14444 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14419 ι ec_h0 C c d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14419 ι ec_h0 C c d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14419 ι ec_h0 C c d) (Nat.add k l) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_14419 ι ec_h0 C c d)

private theorem ec53842_1252_1_14449 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14419 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_14419 ι ec_h0 C c d)

private theorem ec53842_1252_1_14462 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d) ec53842_1252_1_69 ec53842_1252_1_1555 :=
  fun (d : Nat) ↦ ec53842_1252_1_12499 d ec53842_1252_1_69 ec53842_1252_1_859 ec53842_1252_1_1555 (ec53842_1252_1_14146 d)

private theorem ec53842_1252_1_14481 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12593 d) ec53842_1252_1_387 (ec53842_1252_1_12071 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12793 d ec53842_1252_1_387 ec53842_1252_1_2622 (ec53842_1252_1_12071 d) (ec53842_1252_1_13944 d)

private theorem ec53842_1252_1_14593 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d) ec53842_1252_1_62 (ec53842_1252_1_12270 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12888 d ec53842_1252_1_62 ec53842_1252_1_2622 (ec53842_1252_1_12270 d) (ec53842_1252_1_14067 d)

private theorem ec53842_1252_1_14608 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d)) ec53842_1252_1_2622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 ec53842_1252_1_62) :=
  fun (d : Nat) ↦ ec53842_1252_1_12839 d ec53842_1252_1_62 ec53842_1252_1_2622 (ec53842_1252_1_12270 d) (ec53842_1252_1_14067 d)

private theorem ec53842_1252_1_14681 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) ec53842_1252_1_144 ec53842_1252_1_1547 :=
  fun (k : Nat) ↦ ec53842_1252_1_12716 k ec53842_1252_1_144 ec53842_1252_1_859 ec53842_1252_1_1547 (ec53842_1252_1_14328 k)

private theorem ec53842_1252_1_14717 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12431 d)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1181 (nat_lit 1)) :=
  fun (d : Nat) ↦ ec53842_1252_1_12479 d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec53842_1252_1_14462 d)

private theorem ec53842_1252_1_14764 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12593 d) ec53842_1252_1_150 ec53842_1252_1_1392 :=
  fun (d : Nat) ↦ ec53842_1252_1_12793 d ec53842_1252_1_150 (ec53842_1252_1_11873 d) ec53842_1252_1_1392 (ec53842_1252_1_14481 d)

private theorem ec53842_1252_1_14780 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (ec53842_1252_1_5645 ι ec_h0 C c) (ec53842_1252_1_12400 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_11969 ι ec_h0 C c (nat_lit 0) (ec53842_1252_1_12400 k) (ec53842_1252_1_12033 ι ec_h0 C c (nat_lit 0) (ec53842_1252_1_12130 k) (ec53842_1252_1_14244 ι ec_h0 C c S k genericMarker))

private theorem ec53842_1252_1_14810 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11842 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11842 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12300 k (ec53842_1252_1_12186 k (ec53842_1252_1_11956 ι ec_h0 C c (ec53842_1252_1_11842 k) (ec53842_1252_1_11947 ι ec_h0 C c) (ec53842_1252_1_14249 ι ec_h0 C c S k genericMarker)))

private theorem ec53842_1252_1_14814 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13580 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13613 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_1252_1_13580 ι ec_h0 C c d) (ec53842_1252_1_13613 ι ec_h0 C c d) (ec53842_1252_1_13540 ι ec_h0 C c d)

private theorem ec53842_1252_1_14833 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12130 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_11956 ι ec_h0 C c (ec53842_1252_1_12130 k) (ec53842_1252_1_11947 ι ec_h0 C c) (ec53842_1252_1_11969 ι ec_h0 C c (nat_lit 1) (ec53842_1252_1_12130 k) (ec53842_1252_1_14244 ι ec_h0 C c S k genericMarker))

private theorem ec53842_1252_1_14912 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) (Nat.add (nat_lit 0) ec53842_1252_1_2055) Bool.false :=
  fun (d : Nat) ↦ ec53842_1252_1_12641 d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_859 (nat_lit 0) ec53842_1252_1_2055 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_12564 d)) (ec53842_1252_1_12479 d ec53842_1252_1_69 ec53842_1252_1_859 ec53842_1252_1_1555 (ec53842_1252_1_14146 d)) ec53842_1252_1_1806

private theorem ec53842_1252_1_14913 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12807 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_11873 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 (nat_lit 1)) :=
  fun (d : Nat) ↦ ec53842_1252_1_12877 d (nat_lit 1) (ec53842_1252_1_11873 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14593 d)

private theorem ec53842_1252_1_14915 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1066 (nat_lit 1)) :=
  fun (k : Nat) ↦ ec53842_1252_1_12790 k (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8388872)) (ec53842_1252_1_14681 k)

private theorem ec53842_1252_1_15256 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d) ec53842_1252_1_62 (ec53842_1252_1_12988 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_850 (ec53842_1252_1_14046 ι ec_h0 C c d) ec53842_1252_1_62 (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_12988 ι ec_h0 C c d) (ec53842_1252_1_14094 ι ec_h0 C c d)

private theorem ec53842_1252_1_15278 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12564 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_1252_1_859 ec53842_1252_1_3021)) (Nat.add ec53842_1252_1_1931 ec53842_1252_1_2410) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_12564 d) ec53842_1252_1_859 ec53842_1252_1_3021 ec53842_1252_1_1931 ec53842_1252_1_2410 (ec53842_1252_1_12482 d ec53842_1252_1_69 ec53842_1252_1_859 ec53842_1252_1_1555 (ec53842_1252_1_14146 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_12564 d) ec53842_1252_1_2752 ec53842_1252_1_2334 (nat_lit 1) (ec53842_1252_1_12482 d ec53842_1252_1_464 ec53842_1252_1_2752 ec53842_1252_1_3104 (ec53842_1252_1_13734 d)))

private theorem ec53842_1252_1_15280 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12564 d) (Nat.add ec53842_1252_1_1747 ec53842_1252_1_2223) Bool.false :=
  fun (d : Nat) ↦ ec53842_1252_1_12641 d ec53842_1252_1_576 ec53842_1252_1_2752 ec53842_1252_1_1747 ec53842_1252_1_2223 (ec53842_1252_1_12482 d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec53842_1252_1_14462 d)) (ec53842_1252_1_12479 d ec53842_1252_1_464 ec53842_1252_1_2752 ec53842_1252_1_3104 (ec53842_1252_1_13734 d)) ec53842_1252_1_6167

private theorem ec53842_1252_1_15290 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.mul (Nat.succ (nat_lit 2097087)) ec53842_1252_1_2080) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_12869 k ec53842_1252_1_2080 Bool.true (nat_lit 2097087) (ec53842_1252_1_12843 k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_1484 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_12785 k)) (ec53842_1252_1_14915 k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_1252_1_15392 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14371 ι ec_h0 C c d) ec53842_1252_1_519 (ec53842_1252_1_13656 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14407 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_13656 ι ec_h0 C c d) (ec53842_1252_1_14414 ι ec_h0 C c d)

private theorem ec53842_1252_1_15403 :
    ∀ (k : Nat), @LT.lt Real Real.instLT ec53842_1252_1_914 (ec53842_1252_1_12400 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.add ec53842_1252_1_2041 ec53842_1252_1_2530) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_12843 k ec53842_1252_1_914 (ec53842_1252_1_12400 k) ec53842_1252_1_2041 ec53842_1252_1_2530 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_12785 k) ec53842_1252_1_576 ec53842_1252_1_1752 (nat_lit 2097152) (ec53842_1252_1_12772 k (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8388872)) (ec53842_1252_1_14681 k))) (ec53842_1252_1_12790 k ec53842_1252_1_698 (ec53842_1252_1_12400 k) ec53842_1252_1_5611 (ec53842_1252_1_12715 k))

private theorem ec53842_1252_1_15599 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k)) ec53842_1252_1_7957 Bool.true → @LT.lt Real Real.instLT ec53842_1252_1_3983 (ec53842_1252_1_12400 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_1592 (ec53842_1252_1_12607 k) ec53842_1252_1_7957 ec53842_1252_1_3983 (ec53842_1252_1_12400 k) ec53842_1252_1_3957 ec53842_1252_1_2484 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_12785 k) ec53842_1252_1_859 ec53842_1252_1_3056 ec53842_1252_1_1967 ec53842_1252_1_2517 (ec53842_1252_1_12790 k ec53842_1252_1_144 ec53842_1252_1_859 ec53842_1252_1_1547 (ec53842_1252_1_14328 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_12785 k) ec53842_1252_1_2752 ec53842_1252_1_2168 (nat_lit 64) (ec53842_1252_1_12790 k ec53842_1252_1_493 ec53842_1252_1_2752 ec53842_1252_1_3128 (ec53842_1252_1_13948 k)))) (ec53842_1252_1_12772 k ec53842_1252_1_698 (ec53842_1252_1_12400 k) ec53842_1252_1_5611 (ec53842_1252_1_12715 k)) (nat_lit 0) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_15634 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12848 d) (Nat.add ec53842_1252_1_3267 ec53842_1252_1_1146) Bool.false :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_12848 d) (ec53842_1252_1_11880 d) (ec53842_1252_1_11873 d) ec53842_1252_1_3267 ec53842_1252_1_1146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_12848 d) (ec53842_1252_1_239 d) ec53842_1252_1_2622 ec53842_1252_1_1832 ec53842_1252_1_1565 (ec53842_1252_1_12877 d ec53842_1252_1_519 (ec53842_1252_1_239 d) (ec53842_1252_1_12437 d) (ec53842_1252_1_12829 d)) (ec53842_1252_1_12877 d ec53842_1252_1_62 ec53842_1252_1_2622 (ec53842_1252_1_12270 d) (ec53842_1252_1_14067 d))) (ec53842_1252_1_12839 d (nat_lit 1) (ec53842_1252_1_11873 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14593 d)) (ec53842_1252_1_11771 d)

private theorem ec53842_1252_1_15654 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14371 ι ec_h0 C c d) ec53842_1252_1_62 (ec53842_1252_1_12988 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14407 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_12988 ι ec_h0 C c d) (ec53842_1252_1_15392 ι ec_h0 C c d)

private theorem ec53842_1252_1_15661 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5444517870734991237192767348376622333972) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5444517870734991237192767348376622333972) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4574 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15663 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15665 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5444517870734991237192767348376622333972) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5444517870734991237192767348376622333972) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15666 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5444517870734991237192767348376622333972) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5444517870734991237192767348376622333972) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4574 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15667 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15662 ι ec_h0 C c k d s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15662 ι ec_h0 C c k d s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15662 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_15662 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15668 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15662 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15662 ι ec_h0 C c k d s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_15662 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15669 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15662 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15662 ι ec_h0 C c k d s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_15662 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15672 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15662 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15662 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_15662 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15674 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_15662 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15675 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15662 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15662 ι ec_h0 C c k d s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_15662 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15676 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15662 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_15662 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15677 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15662 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15662 ι ec_h0 C c k d s) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_15662 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15678 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_15662 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15679 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15662 ι ec_h0 C c k d s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15662 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_15662 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15865 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) ec53842_1252_1_5327 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.add ec53842_1252_1_5177 ec53842_1252_1_5327) (Bool.or Bool.false Bool.true) :=
  fun (k : Nat) ↦ ec53842_1252_1_12864 k ec53842_1252_1_5177 ec53842_1252_1_5327 Bool.false Bool.true (ec53842_1252_1_12864 k ec53842_1252_1_2221 ec53842_1252_1_3763 Bool.false Bool.false (ec53842_1252_1_12879 k ec53842_1252_1_859 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_1923 (nat_lit 0) (ec53842_1252_1_12772 k ec53842_1252_1_144 ec53842_1252_1_859 ec53842_1252_1_1547 (ec53842_1252_1_14328 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_12785 k)) ec53842_1252_1_1813) (ec53842_1252_1_12869 k ec53842_1252_1_3538 Bool.false (nat_lit 63) (ec53842_1252_1_12879 k ec53842_1252_1_2752 ec53842_1252_1_576 ec53842_1252_1_2183 ec53842_1252_1_1484 (ec53842_1252_1_12772 k ec53842_1252_1_493 ec53842_1252_1_2752 ec53842_1252_1_3128 (ec53842_1252_1_13948 k)) (ec53842_1252_1_14915 k) ec53842_1252_1_6147)))

private theorem ec53842_1252_1_15895 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2140871539058939821703489597506278540679053312) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2140871539058939821703489597506278540679053312) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5680 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15899 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15900 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2140871539058939821703489597506278540679053312) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2140871539058939821703489597506278540679053312) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15901 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2140871539058939821703489597506278540679053312) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2140871539058939821703489597506278540679053312) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5680 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15902 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_15897 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15903 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_15897 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15904 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_15897 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15905 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_15897 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15906 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_15897 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15907 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_15897 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15908 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_15897 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15909 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_15897 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15910 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_15897 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15911 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_15897 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15914 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (ec53842_1252_1_12183 C c d) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12183 C c d) y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15911 ι ec_h0 C c k d s (ec53842_1252_1_12183 C c d)

private theorem ec53842_1252_1_16136 :
    ∀ (d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11873 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1010 (ec53842_1252_1_12807 d) ec53842_1252_1_6471 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11873 d) (nat_lit 0) ec53842_1252_1_1097 (ec53842_1252_1_12981 d) (ec53842_1252_1_14913 d) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_12967 d ec53842_1252_1_2229 ec53842_1252_1_5350 Bool.false Bool.true (ec53842_1252_1_12897 d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 d) (nat_lit 0) ec53842_1252_1_2012 (ec53842_1252_1_12977 d) (ec53842_1252_1_14038 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules d).1) (ec53842_1252_1_12967 d ec53842_1252_1_1970 ec53842_1252_1_4255 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_12848 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622 (nat_lit 0) ec53842_1252_1_1732 (ec53842_1252_1_12977 d) (ec53842_1252_1_14608 d) ec53842_1252_1_11554) (ec53842_1252_1_15634 d)))

private theorem ec53842_1252_1_16162 :
    ∀ (k d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12077 k d) :=
  fun (k d : Nat) ↦ ec53842_1252_1_13003 k d (ec53842_1252_1_12387 k d (ec53842_1252_1_16136 d)) (ec53842_1252_1_13319 k d)

private theorem ec53842_1252_1_16163 :
    ∀ (k d : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12481 k d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12481 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k d : Nat) ↦ ec53842_1252_1_12861 k d (ec53842_1252_1_13182 k d (ec53842_1252_1_12405 d (ec53842_1252_1_11945 d (ec53842_1252_1_11941 d (ec53842_1252_1_16136 d)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))

private theorem ec53842_1252_1_16171 :
    ∀ (k d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12077 k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 s)) :=
  fun (k d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_13329 k d s hs (ec53842_1252_1_16162 k d)

private theorem ec53842_1252_1_16200 :
    ∀ (d : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_11873 d)) :=
  fun (d : Nat) ↦ ec53842_1252_1_12167 d (ec53842_1252_1_1568 (ec53842_1252_1_12593 d) (ec53842_1252_1_2737 ec53842_1252_1_7192) ec53842_1252_1_958 (ec53842_1252_1_11873 d) ec53842_1252_1_2022 ec53842_1252_1_1990 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_12736 d) ec53842_1252_1_576 ec53842_1252_1_1698 (nat_lit 2) (ec53842_1252_1_12717 d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec53842_1252_1_14764 d))) (ec53842_1252_1_12781 d ec53842_1252_1_150 (ec53842_1252_1_11873 d) ec53842_1252_1_1392 (ec53842_1252_1_14481 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_1252_1_12817 d ec53842_1252_1_2689 ec53842_1252_1_7192 Bool.false Bool.false (ec53842_1252_1_12820 d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 d) (nat_lit 0) ec53842_1252_1_2387 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_12736 d)) (ec53842_1252_1_12717 d ec53842_1252_1_769 (ec53842_1252_1_239 d) (ec53842_1252_1_12315 d) (ec53842_1252_1_12770 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules d).1) (ec53842_1252_1_12817 d ec53842_1252_1_3716 ec53842_1252_1_5218 Bool.false Bool.false (ec53842_1252_1_12820 d ec53842_1252_1_958 ec53842_1252_1_2622 ec53842_1252_1_2095 ec53842_1252_1_2264 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_12736 d) ec53842_1252_1_576 ec53842_1252_1_1655 (nat_lit 2) (ec53842_1252_1_12781 d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec53842_1252_1_14764 d))) (ec53842_1252_1_12717 d ec53842_1252_1_387 ec53842_1252_1_2622 (ec53842_1252_1_12071 d) (ec53842_1252_1_13944 d)) ec53842_1252_1_6107) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_12736 d) (ec53842_1252_1_11880 d) (ec53842_1252_1_11873 d) ec53842_1252_1_4086 ec53842_1252_1_1963 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_12736 d) (ec53842_1252_1_239 d) ec53842_1252_1_2622 ec53842_1252_1_2544 ec53842_1252_1_2311 (ec53842_1252_1_12781 d ec53842_1252_1_769 (ec53842_1252_1_239 d) (ec53842_1252_1_12315 d) (ec53842_1252_1_12770 d)) (ec53842_1252_1_12781 d ec53842_1252_1_387 ec53842_1252_1_2622 (ec53842_1252_1_12071 d) (ec53842_1252_1_13944 d))) (ec53842_1252_1_12717 d ec53842_1252_1_150 (ec53842_1252_1_11873 d) ec53842_1252_1_1392 (ec53842_1252_1_14481 d)) (ec53842_1252_1_11771 d)))))

private theorem ec53842_1252_1_16201 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_4429 (ec53842_1252_1_15616 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15665 ι ec_h0 C c k d s ec53842_1252_1_4429 (ec53842_1252_1_12446 d) (ec53842_1252_1_15616 ι ec_h0 C c k d s) (ec53842_1252_1_15663 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16292 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_5492 (ec53842_1252_1_15857 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_5492 (ec53842_1252_1_12396 C c d) (ec53842_1252_1_15857 ι ec_h0 C c k d s) (ec53842_1252_1_15899 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16367 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_4295 (ec53842_1252_1_15575 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15665 ι ec_h0 C c k d s ec53842_1252_1_4295 (ec53842_1252_1_12769 k d) (ec53842_1252_1_15575 ι ec_h0 C c k d s) (ec53842_1252_1_16201 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16371 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d : Nat) ↦ ec53842_1252_1_12691 k d (ec53842_1252_1_11956 ι ec_h0 C c (ec53842_1252_1_239 k) (ec53842_1252_1_11947 ι ec_h0 C c) (ec53842_1252_1_11969 ι ec_h0 C c (nat_lit 3) (ec53842_1252_1_239 k) (ec53842_1252_1_13687 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_1010 (ec53842_1252_1_12404 d) (ec53842_1252_1_1816 ec53842_1252_1_5517) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12212 d) (nat_lit 0) ec53842_1252_1_1832 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_12491 d)) (ec53842_1252_1_12483 d ec53842_1252_1_519 (ec53842_1252_1_12212 d) ec53842_1252_1_4563 (ec53842_1252_1_12525 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_12657 d ec53842_1252_1_1546 ec53842_1252_1_5517 Bool.false Bool.true (ec53842_1252_1_12627 d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_859 (nat_lit 0) ec53842_1252_1_1146 (ec53842_1252_1_12673 d) (ec53842_1252_1_12519 d (nat_lit 1) ec53842_1252_1_859 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14137 d)) ec53842_1252_1_1806) (ec53842_1252_1_12657 d ec53842_1252_1_1970 ec53842_1252_1_4435 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_12491 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2752 (nat_lit 0) ec53842_1252_1_1732 (ec53842_1252_1_12673 d) (ec53842_1252_1_12519 d ec53842_1252_1_62 ec53842_1252_1_2752 ec53842_1252_1_2058 (ec53842_1252_1_13720 d)) ec53842_1252_1_7811) (ec53842_1252_1_12627 d ec53842_1252_1_3982 (ec53842_1252_1_12212 d) ec53842_1252_1_3085 ec53842_1252_1_2012 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_12491 d) ec53842_1252_1_859 ec53842_1252_1_3021 ec53842_1252_1_1097 ec53842_1252_1_1959 (ec53842_1252_1_12483 d (nat_lit 1) ec53842_1252_1_859 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14137 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_12491 d) ec53842_1252_1_2752 ec53842_1252_1_1565 (nat_lit 1) (ec53842_1252_1_12483 d ec53842_1252_1_62 ec53842_1252_1_2752 ec53842_1252_1_2058 (ec53842_1252_1_13720 d)))) (ec53842_1252_1_12519 d ec53842_1252_1_519 (ec53842_1252_1_12212 d) ec53842_1252_1_4563 (ec53842_1252_1_12525 d)) (ec53842_1252_1_16200 d)))))

private theorem ec53842_1252_1_16375 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d : Nat) ↦ ec53842_1252_1_13188 k d (ec53842_1252_1_16371 ι ec_h0 C c S k genericMarker d)

private theorem ec53842_1252_1_16379 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12130 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12362 k (ec53842_1252_1_13331 k (ec53842_1252_1_12356 k (ec53842_1252_1_14833 ι ec_h0 C c S k genericMarker)) (ec53842_1252_1_15599 k (ec53842_1252_1_15865 k (ec53842_1252_1_13227 k (ec53842_1252_1_15403 k (ec53842_1252_1_1290 (ec53842_1252_1_12009 ι ec_h0 C c) (ec53842_1252_1_12400 k) (ec53842_1252_1_1061 (ec53842_1252_1_8014 ι ec_h0 C c) ec53842_1252_1_5748 ec53842_1252_1_914 (ec53842_1252_1_12009 ι ec_h0 C c) ec53842_1252_1_1426 ec53842_1252_1_1929 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_12028 ι ec_h0 C c) ec53842_1252_1_576 ec53842_1252_1_1236 (nat_lit 2097152) (ec53842_1252_1_12019 ι ec_h0 C c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec53842_1252_1_12017 ι ec_h0 C c))) (ec53842_1252_1_11949 ι ec_h0 C c ec53842_1252_1_346 (ec53842_1252_1_12009 ι ec_h0 C c) ec53842_1252_1_4299 (ec53842_1252_1_11950 ι ec_h0 C c)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12028 ι ec_h0 C c) ec53842_1252_1_3365 ec53842_1252_1_3416 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_12028 ι ec_h0 C c) ec53842_1252_1_3002 Bool.false (nat_lit 1048575) (ec53842_1252_1_12013 ι ec_h0 C c ec53842_1252_1_958 ec53842_1252_1_2622 ec53842_1252_1_1508 ec53842_1252_1_1729 (ec53842_1252_1_12024 ι ec_h0 C c ec53842_1252_1_576 ec53842_1252_1_1229 (nat_lit 2) (ec53842_1252_1_11949 ι ec_h0 C c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec53842_1252_1_12017 ι ec_h0 C c))) (ec53842_1252_1_12019 ι ec_h0 C c ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 (ec53842_1252_1_12034 ι ec_h0 C c)) ec53842_1252_1_6107)) (ec53842_1252_1_12013 ι ec_h0 C c ec53842_1252_1_2894 (ec53842_1252_1_12009 ι ec_h0 C c) ec53842_1252_1_2059 ec53842_1252_1_2021 (ec53842_1252_1_12024 ι ec_h0 C c ec53842_1252_1_2622 ec53842_1252_1_1416 (nat_lit 1048576) (ec53842_1252_1_11949 ι ec_h0 C c ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 (ec53842_1252_1_12034 ι ec_h0 C c))) (ec53842_1252_1_12019 ι ec_h0 C c ec53842_1252_1_346 (ec53842_1252_1_12009 ι ec_h0 C c) ec53842_1252_1_4299 (ec53842_1252_1_11950 ι ec_h0 C c)) (ec53842_1252_1_12005 ι ec_h0 C c ec53842_1252_1_2622 (ec53842_1252_1_12011 ι ec_h0 C c ec53842_1252_1_960 ec53842_1252_1_2835 (ec53842_1252_1_9536 ι ec_h0 C c))).1))) (ec53842_1252_1_14780 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_15290 k)))))

private theorem ec53842_1252_1_16387 :
    ∀ (d : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_12212 d)) :=
  fun (d : Nat) ↦ ec53842_1252_1_12427 d (ec53842_1252_1_1444 (ec53842_1252_1_12431 d) ec53842_1252_1_7942 ec53842_1252_1_576 (ec53842_1252_1_12212 d) ec53842_1252_1_1429 ec53842_1252_1_2427 (ec53842_1252_1_14717 d) (ec53842_1252_1_13710 d) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_1252_1_12979 d Bool.false (ec53842_1252_1_14912 d) (ec53842_1252_1_12970 d Bool.false (ec53842_1252_1_15280 d) (ec53842_1252_1_12641 d ec53842_1252_1_3982 (ec53842_1252_1_12212 d) ec53842_1252_1_3810 ec53842_1252_1_2412 (ec53842_1252_1_15278 d) (ec53842_1252_1_13753 d) (ec53842_1252_1_16200 d)))))

private theorem ec53842_1252_1_16441 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_5418 (ec53842_1252_1_15788 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_5418 (ec53842_1252_1_12883 ι ec_h0 C c d) (ec53842_1252_1_15788 ι ec_h0 C c k d s) (ec53842_1252_1_16292 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16454 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_4087 (ec53842_1252_1_15452 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15665 ι ec_h0 C c k d s ec53842_1252_1_4087 (ec53842_1252_1_13602 ι ec_h0 C c d) (ec53842_1252_1_15452 ι ec_h0 C c k d s) (ec53842_1252_1_16367 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16489 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_3815 (ec53842_1252_1_15362 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15665 ι ec_h0 C c k d s ec53842_1252_1_3815 (ec53842_1252_1_13674 ι ec_h0 C c d) (ec53842_1252_1_15362 ι ec_h0 C c k d s) (ec53842_1252_1_16454 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16497 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_5286 (ec53842_1252_1_15721 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_5286 (ec53842_1252_1_13689 ι ec_h0 C c d) (ec53842_1252_1_15721 ι ec_h0 C c k d s) (ec53842_1252_1_16441 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16501 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_13535 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1010 (ec53842_1252_1_14371 ι ec_h0 C c d) ec53842_1252_1_6205 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_13535 ι ec_h0 C c d) (nat_lit 0) ec53842_1252_1_1832 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_14419 ι ec_h0 C c d)) (ec53842_1252_1_14426 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_13656 ι ec_h0 C c d) (ec53842_1252_1_14414 ι ec_h0 C c d)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_14444 ι ec_h0 C c d ec53842_1252_1_1546 ec53842_1252_1_5382 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_14419 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12613 ι ec_h0 C c d) (nat_lit 0) ec53842_1252_1_1146 (ec53842_1252_1_14449 ι ec_h0 C c d) (ec53842_1252_1_14421 ι ec_h0 C c d (nat_lit 1) (ec53842_1252_1_12613 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_15654 ι ec_h0 C c d)) (ec53842_1252_1_12692 ι ec_h0 C c d)) (ec53842_1252_1_14444 ι ec_h0 C c d ec53842_1252_1_1970 ec53842_1252_1_4187 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_14419 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12705 ι ec_h0 d) (nat_lit 0) ec53842_1252_1_1732 (ec53842_1252_1_14449 ι ec_h0 C c d) (ec53842_1252_1_14421 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_12988 ι ec_h0 C c d) (ec53842_1252_1_15392 ι ec_h0 C c d)) (ec53842_1252_1_14214 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_14419 ι ec_h0 C c d) (ec53842_1252_1_13558 ι ec_h0 C c d) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_2803 ec53842_1252_1_2012 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_14419 ι ec_h0 C c d) (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_1097 ec53842_1252_1_1565 (ec53842_1252_1_14426 ι ec_h0 C c d (nat_lit 1) (ec53842_1252_1_12613 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_15654 ι ec_h0 C c d)) (ec53842_1252_1_14426 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_12988 ι ec_h0 C c d) (ec53842_1252_1_15392 ι ec_h0 C c d))) (ec53842_1252_1_14421 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_13656 ι ec_h0 C c d) (ec53842_1252_1_14414 ι ec_h0 C c d)) (ec53842_1252_1_13474 ι ec_h0 C c d))))

private theorem ec53842_1252_1_16524 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_3718 (ec53842_1252_1_15326 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15665 ι ec_h0 C c k d s ec53842_1252_1_3718 (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_15326 ι ec_h0 C c k d s) (ec53842_1252_1_16489 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16537 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_5077 (ec53842_1252_1_15664 ι ec_h0 C c k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_5077 (ec53842_1252_1_11852 s) (ec53842_1252_1_15664 ι ec_h0 C c k d) (ec53842_1252_1_16497 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16545 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_3493 (ec53842_1252_1_15291 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15665 ι ec_h0 C c k d s ec53842_1252_1_3493 (ec53842_1252_1_12481 k d) (ec53842_1252_1_15291 ι ec_h0 C c k d s) (ec53842_1252_1_16524 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16567 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_3308 (ec53842_1252_1_15262 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15665 ι ec_h0 C c k d s ec53842_1252_1_3308 (ec53842_1252_1_12351 k d) (ec53842_1252_1_15262 ι ec_h0 C c k d s) (ec53842_1252_1_16545 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16571 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_4944 (ec53842_1252_1_15628 ι ec_h0 C c k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_4944 (ec53842_1252_1_12376 k d) (ec53842_1252_1_15628 ι ec_h0 C c k d) (ec53842_1252_1_16537 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16590 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_2955 (ec53842_1252_1_15152 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15665 ι ec_h0 C c k d s ec53842_1252_1_2955 (ec53842_1252_1_12883 ι ec_h0 C c d) (ec53842_1252_1_15152 ι ec_h0 C c k d s) (ec53842_1252_1_16567 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16603 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_4823 (ec53842_1252_1_15611 ι ec_h0 C c k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_4823 (ec53842_1252_1_338 C) (ec53842_1252_1_15611 ι ec_h0 C c k d) (ec53842_1252_1_16571 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16615 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_2765 (ec53842_1252_1_14731 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15665 ι ec_h0 C c k d s ec53842_1252_1_2765 (ec53842_1252_1_13689 ι ec_h0 C c d) (ec53842_1252_1_14731 ι ec_h0 C c k d s) (ec53842_1252_1_16590 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16628 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_2675 (ec53842_1252_1_14595 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15665 ι ec_h0 C c k d s ec53842_1252_1_2675 (ec53842_1252_1_12130 k) (ec53842_1252_1_14595 ι ec_h0 C c k d s) (ec53842_1252_1_16615 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16633 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_4552 (ec53842_1252_1_15601 ι ec_h0 C c k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_4552 (ec53842_1252_1_344 c) (ec53842_1252_1_15601 ι ec_h0 C c k d) (ec53842_1252_1_16603 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16644 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s)) (ec53842_1252_1_11842 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4574 ec53842_1252_1_2508) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15661 ι ec_h0 C c k d s ec53842_1252_1_2508 (ec53842_1252_1_11842 k) (ec53842_1252_1_14432 ι ec_h0 C c k d s) (ec53842_1252_1_16628 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16645 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_2508 (ec53842_1252_1_14432 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15665 ι ec_h0 C c k d s ec53842_1252_1_2508 (ec53842_1252_1_11842 k) (ec53842_1252_1_14432 ι ec_h0 C c k d s) (ec53842_1252_1_16628 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16659 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_2151 (ec53842_1252_1_14231 ι ec_h0 C c k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15665 ι ec_h0 C c k d s ec53842_1252_1_2151 (ec53842_1252_1_11852 s) (ec53842_1252_1_14231 ι ec_h0 C c k d) (ec53842_1252_1_16645 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16662 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_4356 (ec53842_1252_1_15576 ι ec_h0 C c k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_4356 (ec53842_1252_1_11860 C d) (ec53842_1252_1_15576 ι ec_h0 C c k d) (ec53842_1252_1_16633 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16670 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_1873 (ec53842_1252_1_13911 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15665 ι ec_h0 C c k d s ec53842_1252_1_1873 (ec53842_1252_1_12376 k d) (ec53842_1252_1_13911 ι ec_h0 C c d) (ec53842_1252_1_16659 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16680 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)) (ec53842_1252_1_12183 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5680 ec53842_1252_1_4294) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_4294 (ec53842_1252_1_12183 C c d) (ec53842_1252_1_15537 ι ec_h0 C c k d) (ec53842_1252_1_16662 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16681 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_4294 (ec53842_1252_1_15537 ι ec_h0 C c k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_4294 (ec53842_1252_1_12183 C c d) (ec53842_1252_1_15537 ι ec_h0 C c k d) (ec53842_1252_1_16662 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16683 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_1777 (ec53842_1252_1_13589 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15665 ι ec_h0 C c k d s ec53842_1252_1_1777 (ec53842_1252_1_12009 ι ec_h0 C c) (ec53842_1252_1_13589 ι ec_h0 C c d) (ec53842_1252_1_16670 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16699 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_1019 (ec53842_1252_1_13079 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15665 ι ec_h0 C c k d s ec53842_1252_1_1019 (ec53842_1252_1_12183 C c d) (ec53842_1252_1_13079 ι ec_h0 C c d) (ec53842_1252_1_16683 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16710 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_4112 (ec53842_1252_1_15464 ι ec_h0 C c k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_4112 (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_15464 ι ec_h0 C c k d) (ec53842_1252_1_16681 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16711 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_690 ec53842_1252_1_5591 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15665 ι ec_h0 C c k d s ec53842_1252_1_690 (ec53842_1252_1_12613 ι ec_h0 C c d) ec53842_1252_1_5591 (ec53842_1252_1_16699 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16712 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s)) (ec53842_1252_1_12613 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4574 ec53842_1252_1_690) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15661 ι ec_h0 C c k d s ec53842_1252_1_690 (ec53842_1252_1_12613 ι ec_h0 C c d) ec53842_1252_1_5591 (ec53842_1252_1_16699 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16722 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_535 ec53842_1252_1_3133 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15665 ι ec_h0 C c k d s ec53842_1252_1_535 ec53842_1252_1_2752 ec53842_1252_1_3133 (ec53842_1252_1_16711 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16729 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_3836 (ec53842_1252_1_15431 ι ec_h0 C c k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_3836 (ec53842_1252_1_12446 d) (ec53842_1252_1_15431 ι ec_h0 C c k d) (ec53842_1252_1_16710 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16730 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_268 ec53842_1252_1_1693 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15665 ι ec_h0 C c k d s ec53842_1252_1_268 ec53842_1252_1_859 ec53842_1252_1_1693 (ec53842_1252_1_16722 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16740 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4574 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15661 ι ec_h0 C c k d s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5444517870734991237192767348376622333972)) (ec53842_1252_1_16730 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16749 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_3636 (ec53842_1252_1_15400 ι ec_h0 C c k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_3636 (ec53842_1252_1_12769 k d) (ec53842_1252_1_15400 ι ec_h0 C c k d) (ec53842_1252_1_16729 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16750 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15662 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_4848) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15679 ι ec_h0 C c k d s ec53842_1252_1_576 ec53842_1252_1_4848 (nat_lit 1048576) (ec53842_1252_1_16740 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16766 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_3471 (ec53842_1252_1_15378 ι ec_h0 C c k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_3471 (ec53842_1252_1_239 d) (ec53842_1252_1_15378 ι ec_h0 C c k d) (ec53842_1252_1_16749 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16778 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_3203 (ec53842_1252_1_15270 ι ec_h0 C c k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_3203 (ec53842_1252_1_13602 ι ec_h0 C c d) (ec53842_1252_1_15270 ι ec_h0 C c k d) (ec53842_1252_1_16766 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16788 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_3096 (ec53842_1252_1_15071 ι ec_h0 C c k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_3096 (ec53842_1252_1_13674 ι ec_h0 C c d) (ec53842_1252_1_15071 ι ec_h0 C c k d) (ec53842_1252_1_16778 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16795 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_2827 (ec53842_1252_1_14690 ι ec_h0 C c k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_2827 (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_14690 ι ec_h0 C c k d) (ec53842_1252_1_16788 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16800 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_2627 (ec53842_1252_1_14547 ι ec_h0 C c k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_2627 (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_14547 ι ec_h0 C c k d) (ec53842_1252_1_16795 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16806 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_2546 (ec53842_1252_1_14248 ι ec_h0 C c k d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_2546 (ec53842_1252_1_12481 k d) (ec53842_1252_1_14248 ι ec_h0 C c k d) (ec53842_1252_1_16800 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16809 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_2170 (ec53842_1252_1_13923 ι ec_h0 C c k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_2170 (ec53842_1252_1_12351 k d) (ec53842_1252_1_13923 ι ec_h0 C c k) (ec53842_1252_1_16806 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16812 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_1911 (ec53842_1252_1_13507 ι ec_h0 C c k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_1911 (ec53842_1252_1_12400 k) (ec53842_1252_1_13507 ι ec_h0 C c k) (ec53842_1252_1_16809 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16816 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)) (ec53842_1252_1_12130 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5680 ec53842_1252_1_1757) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_1757 (ec53842_1252_1_12130 k) (ec53842_1252_1_12852 ι ec_h0 C c k) (ec53842_1252_1_16812 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16817 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_1757 (ec53842_1252_1_12852 ι ec_h0 C c k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_1757 (ec53842_1252_1_12130 k) (ec53842_1252_1_12852 ι ec_h0 C c k) (ec53842_1252_1_16812 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16820 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_1059 (ec53842_1252_1_11957 ι ec_h0 C c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_1059 (ec53842_1252_1_11842 k) (ec53842_1252_1_11957 ι ec_h0 C c) (ec53842_1252_1_16817 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16824 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 17179869183)) ec53842_1252_1_8504) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_15674 ι ec_h0 C c k d s ec53842_1252_1_8504 Bool.false (nat_lit 17179869183) (ec53842_1252_1_15675 ι ec_h0 C c k d s (ec53842_1252_1_12376 k d) (ec53842_1252_1_11852 s) ec53842_1252_1_5648 ec53842_1252_1_5865 (ec53842_1252_1_15666 ι ec_h0 C c k d s ec53842_1252_1_1873 (ec53842_1252_1_12376 k d) (ec53842_1252_1_13911 ι ec_h0 C c d) (ec53842_1252_1_16659 ι ec_h0 C c k d s)) (ec53842_1252_1_15661 ι ec_h0 C c k d s ec53842_1252_1_2151 (ec53842_1252_1_11852 s) (ec53842_1252_1_14231 ι ec_h0 C c k d) (ec53842_1252_1_16645 ι ec_h0 C c k d s)) (ec53842_1252_1_16171 k d s hs))

private theorem ec53842_1252_1_16826 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)) (ec53842_1252_1_12009 ι ec_h0 C c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5680 ec53842_1252_1_679) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_679 (ec53842_1252_1_12009 ι ec_h0 C c) ec53842_1252_1_5607 (ec53842_1252_1_16820 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16827 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_679 ec53842_1252_1_5607 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_679 (ec53842_1252_1_12009 ι ec_h0 C c) ec53842_1252_1_5607 (ec53842_1252_1_16820 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16828 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12009 ι ec_h0 C c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5680 ec53842_1252_1_679) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_679 (ec53842_1252_1_12009 ι ec_h0 C c) ec53842_1252_1_5607 (ec53842_1252_1_16820 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16829 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_965 ec53842_1252_1_5928 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11842 k) ec53842_1252_1_965) (Nat.add ec53842_1252_1_6369 ec53842_1252_1_5928) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15911 ι ec_h0 C c k d s (ec53842_1252_1_11842 k) ec53842_1252_1_965 ec53842_1252_1_6369 ec53842_1252_1_5928 (ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_1059 (ec53842_1252_1_11842 k) (ec53842_1252_1_11957 ι ec_h0 C c) (ec53842_1252_1_16817 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_16833 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12446 d)) ec53842_1252_1_7546 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11842 k) (ec53842_1252_1_12446 d))) (Nat.add ec53842_1252_1_6400 ec53842_1252_1_7546) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_15897 ι ec_h0 C c k d s) (ec53842_1252_1_11842 k) (ec53842_1252_1_12446 d) ec53842_1252_1_6400 ec53842_1252_1_7546 (ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_1059 (ec53842_1252_1_11842 k) (ec53842_1252_1_11957 ι ec_h0 C c) (ec53842_1252_1_16817 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_16834 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (ec53842_1252_1_12146 k) ec53842_1252_1_8805 → @LT.lt Real Real.instLT (ec53842_1252_1_12360 k) (ec53842_1252_1_12146 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6609 ec53842_1252_1_8805) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15905 ι ec_h0 C c k d s (ec53842_1252_1_12360 k) (ec53842_1252_1_12146 k) ec53842_1252_1_6609 ec53842_1252_1_8805 (ec53842_1252_1_15907 ι ec_h0 C c k d s (ec53842_1252_1_12130 k) ec53842_1252_1_6464 (nat_lit 65536) (ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_1757 (ec53842_1252_1_12130 k) (ec53842_1252_1_12852 ι ec_h0 C c k) (ec53842_1252_1_16812 ι ec_h0 C c k d s)))

private theorem ec53842_1252_1_16840 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 6755399441055743)) ec53842_1252_1_9876) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_9876 Bool.false (nat_lit 6755399441055743) (ec53842_1252_1_15909 ι ec_h0 C c k d s (ec53842_1252_1_13689 ι ec_h0 C c d) (ec53842_1252_1_13674 ι ec_h0 C c d) ec53842_1252_1_8215 ec53842_1252_1_7151 (ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_5286 (ec53842_1252_1_13689 ι ec_h0 C c d) (ec53842_1252_1_15721 ι ec_h0 C c k d s) (ec53842_1252_1_16441 ι ec_h0 C c k d s)) (ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_3096 (ec53842_1252_1_13674 ι ec_h0 C c d) (ec53842_1252_1_15071 ι ec_h0 C c k d) (ec53842_1252_1_16778 ι ec_h0 C c k d s)) (ec53842_1252_1_14814 ι ec_h0 C c d))

private theorem ec53842_1252_1_16848 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) ec53842_1252_1_8789 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8561 ec53842_1252_1_8789) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_15678 ι ec_h0 C c k d s ec53842_1252_1_8561 ec53842_1252_1_8789 Bool.false Bool.true (ec53842_1252_1_16824 ι ec_h0 C c k d s hs)

private theorem ec53842_1252_1_16856 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12130 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5005 ec53842_1252_1_6095) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15668 ι ec_h0 C c k d s ec53842_1252_1_945 (ec53842_1252_1_12130 k) ec53842_1252_1_5005 ec53842_1252_1_6095 (ec53842_1252_1_15672 ι ec_h0 C c k d s ec53842_1252_1_576 ec53842_1252_1_4825 (nat_lit 18446744073709551616) (ec53842_1252_1_15666 ι ec_h0 C c k d s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5444517870734991237192767348376622333972)) (ec53842_1252_1_16730 ι ec_h0 C c k d s))) (ec53842_1252_1_15661 ι ec_h0 C c k d s ec53842_1252_1_2675 (ec53842_1252_1_12130 k) (ec53842_1252_1_14595 ι ec_h0 C c k d s) (ec53842_1252_1_16615 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_16858 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_516 ec53842_1252_1_3119 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_516 ec53842_1252_1_2752 ec53842_1252_1_3119 (ec53842_1252_1_16827 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16859 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_2752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5680 ec53842_1252_1_516) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_516 ec53842_1252_1_2752 ec53842_1252_1_3119 (ec53842_1252_1_16827 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16860 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)) ec53842_1252_1_2752 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5680 ec53842_1252_1_516) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_516 ec53842_1252_1_2752 ec53842_1252_1_3119 (ec53842_1252_1_16827 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16861 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (ec53842_1252_1_12400 k) ec53842_1252_1_6581 → @LT.lt Real Real.instLT (ec53842_1252_1_12009 ι ec_h0 C c) (ec53842_1252_1_12400 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6255 ec53842_1252_1_6581) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15905 ι ec_h0 C c k d s (ec53842_1252_1_12009 ι ec_h0 C c) (ec53842_1252_1_12400 k) ec53842_1252_1_6255 ec53842_1252_1_6581 (ec53842_1252_1_16828 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16862 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_239 d) (ec53842_1252_1_338 C)) (Nat.add ec53842_1252_1_7402 ec53842_1252_1_7965) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15911 ι ec_h0 C c k d s (ec53842_1252_1_239 d) (ec53842_1252_1_338 C) ec53842_1252_1_7402 ec53842_1252_1_7965 (ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_3471 (ec53842_1252_1_239 d) (ec53842_1252_1_15378 ι ec_h0 C c k d) (ec53842_1252_1_16749 ι ec_h0 C c k d s)) (ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_4823 (ec53842_1252_1_338 C) (ec53842_1252_1_15611 ι ec_h0 C c k d) (ec53842_1252_1_16571 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_16864 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_10857 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9918 ec53842_1252_1_10857) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_9918 ec53842_1252_1_10857 Bool.false Bool.false (ec53842_1252_1_16840 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16877 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15662 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11842 k) ec53842_1252_1_965) (Nat.add ec53842_1252_1_5967 ec53842_1252_1_4972) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15667 ι ec_h0 C c k d s (ec53842_1252_1_11842 k) ec53842_1252_1_965 ec53842_1252_1_5967 ec53842_1252_1_4972 (ec53842_1252_1_16644 ι ec_h0 C c k d s) (ec53842_1252_1_16750 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16879 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT (ec53842_1252_1_12973 k d) (ec53842_1252_1_12724 k d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7193 ec53842_1252_1_8553) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15668 ι ec_h0 C c k d s (ec53842_1252_1_12973 k d) (ec53842_1252_1_12724 k d) ec53842_1252_1_7193 ec53842_1252_1_8553 (ec53842_1252_1_15672 ι ec_h0 C c k d s (ec53842_1252_1_12769 k d) ec53842_1252_1_7057 (nat_lit 65536) (ec53842_1252_1_15666 ι ec_h0 C c k d s ec53842_1252_1_4295 (ec53842_1252_1_12769 k d) (ec53842_1252_1_15575 ι ec_h0 C c k d s) (ec53842_1252_1_16201 ι ec_h0 C c k d s))) (ec53842_1252_1_15667 ι ec_h0 C c k d s (ec53842_1252_1_12481 k d) ec53842_1252_1_965 ec53842_1252_1_6619 ec53842_1252_1_4972 (ec53842_1252_1_15661 ι ec_h0 C c k d s ec53842_1252_1_3493 (ec53842_1252_1_12481 k d) (ec53842_1252_1_15291 ι ec_h0 C c k d s) (ec53842_1252_1_16524 ι ec_h0 C c k d s)) (ec53842_1252_1_16750 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_16880 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_31 ec53842_1252_1_1646 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15900 ι ec_h0 C c k d s ec53842_1252_1_31 ec53842_1252_1_859 ec53842_1252_1_1646 (ec53842_1252_1_16858 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16881 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_859) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5680 ec53842_1252_1_31) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_31 ec53842_1252_1_859 ec53842_1252_1_1646 (ec53842_1252_1_16858 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16882 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)) ec53842_1252_1_859 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5680 ec53842_1252_1_31) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_31 ec53842_1252_1_859 ec53842_1252_1_1646 (ec53842_1252_1_16858 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16883 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec53842_1252_1_2752) (Nat.mul (nat_lit 1) ec53842_1252_1_6145) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15910 ι ec_h0 C c k d s ec53842_1252_1_2752 ec53842_1252_1_6145 (nat_lit 1) (ec53842_1252_1_16860 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16884 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_576 ec53842_1252_1_5778 → @Eq Real ec53842_1252_1_2752 ec53842_1252_1_576 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6090 ec53842_1252_1_5778) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15909 ι ec_h0 C c k d s ec53842_1252_1_2752 ec53842_1252_1_576 ec53842_1252_1_6090 ec53842_1252_1_5778 (ec53842_1252_1_16859 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16911 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5680 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15895 ι ec_h0 C c k d s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2140871539058939821703489597506278540679053312)) (ec53842_1252_1_16880 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16912 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5680 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15901 ι ec_h0 C c k d s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2140871539058939821703489597506278540679053312)) (ec53842_1252_1_16880 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16915 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (ec53842_1252_1_12446 d) ec53842_1252_1_7537 → @LE.le Real Real.instLE ec53842_1252_1_859 (ec53842_1252_1_12446 d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5929 ec53842_1252_1_7537) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15903 ι ec_h0 C c k d s ec53842_1252_1_859 (ec53842_1252_1_12446 d) ec53842_1252_1_5929 ec53842_1252_1_7537 (ec53842_1252_1_16881 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16917 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (Nat.add (Nat.add ec53842_1252_1_11530 ec53842_1252_1_11609) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec53842_1252_1_5345) ec53842_1252_1_5222)))) Bool.true → ∀ (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s)) (Nat.add ec53842_1252_1_11530 ec53842_1252_1_11609) s_1 → @LE.le Real Real.instLE (ec53842_1252_1_12613 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_12183 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11530 ec53842_1252_1_11609) (ec53842_1252_1_12613 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_12183 C c d)) ec53842_1252_1_5222 (Nat.mul (nat_lit 2) ec53842_1252_1_5345) (ec53842_1252_1_16712 ι ec_h0 C c k d s) (ec53842_1252_1_15672 ι ec_h0 C c k d s (ec53842_1252_1_12183 C c d) ec53842_1252_1_5345 (nat_lit 2) (ec53842_1252_1_15666 ι ec_h0 C c k d s ec53842_1252_1_1019 (ec53842_1252_1_12183 C c d) (ec53842_1252_1_13079 ι ec_h0 C c d) (ec53842_1252_1_16683 ι ec_h0 C c k d s)))

private theorem ec53842_1252_1_16918 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (Nat.add (Nat.add ec53842_1252_1_11530 ec53842_1252_1_11609) (Nat.mul (Nat.succ (nat_lit 2621439)) (Nat.add (Nat.mul (nat_lit 2) ec53842_1252_1_5345) ec53842_1252_1_5222)))) Bool.true → ∀ (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s)) (Nat.add ec53842_1252_1_11530 ec53842_1252_1_11609) s_1 → @LE.le Real Real.instLE (ec53842_1252_1_12613 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_12183 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16917 ι ec_h0 C c k d s (nat_lit 2621439)

private theorem ec53842_1252_1_16919 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s)) (Nat.add ec53842_1252_1_11530 ec53842_1252_1_11609) s_1 → @LE.le Real Real.instLE (ec53842_1252_1_12613 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_12183 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16918 ι ec_h0 C c k d s (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_16920 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s)) (Nat.add ec53842_1252_1_11530 ec53842_1252_1_11609) Bool.true → @LE.le Real Real.instLE (ec53842_1252_1_12613 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_12183 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16919 ι ec_h0 C c k d s Bool.true

private theorem ec53842_1252_1_16924 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_13602 ι ec_h0 C c d) (ec53842_1252_1_13010 ι ec_h0 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6891 ec53842_1252_1_8528) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15675 ι ec_h0 C c k d s (ec53842_1252_1_13602 ι ec_h0 C c d) (ec53842_1252_1_13010 ι ec_h0 C c d) ec53842_1252_1_6891 ec53842_1252_1_8528 (ec53842_1252_1_15666 ι ec_h0 C c k d s ec53842_1252_1_4087 (ec53842_1252_1_13602 ι ec_h0 C c d) (ec53842_1252_1_15452 ι ec_h0 C c k d s) (ec53842_1252_1_16367 ι ec_h0 C c k d s)) (ec53842_1252_1_15667 ι ec_h0 C c k d s (ec53842_1252_1_12883 ι ec_h0 C c d) ec53842_1252_1_3021 ec53842_1252_1_6358 ec53842_1252_1_5211 (ec53842_1252_1_15661 ι ec_h0 C c k d s ec53842_1252_1_2955 (ec53842_1252_1_12883 ι ec_h0 C c d) (ec53842_1252_1_15152 ι ec_h0 C c k d s) (ec53842_1252_1_16567 ι ec_h0 C c k d s)) (ec53842_1252_1_15679 ι ec_h0 C c k d s ec53842_1252_1_2752 ec53842_1252_1_5064 (nat_lit 1) (ec53842_1252_1_15661 ι ec_h0 C c k d s ec53842_1252_1_535 ec53842_1252_1_2752 ec53842_1252_1_3133 (ec53842_1252_1_16711 ι ec_h0 C c k d s))))

private theorem ec53842_1252_1_16933 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7193 ec53842_1252_1_8553) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16879 ι ec_h0 C c k d s (ec53842_1252_1_16163 k d)

private theorem ec53842_1252_1_16937 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real ec53842_1252_1_859 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add (nat_lit 0) ec53842_1252_1_6009) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15904 ι ec_h0 C c k d s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_859 (nat_lit 0) ec53842_1252_1_6009 (ec53842_1252_1_15906 ι ec_h0 C c k d s) (ec53842_1252_1_16882 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16938 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53842_1252_1_576)) (Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_5799) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15907 ι ec_h0 C c k d s ec53842_1252_1_576 ec53842_1252_1_5799 (nat_lit 18446744073709551616) (ec53842_1252_1_16911 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16939 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add (nat_lit 0) ec53842_1252_1_6009) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16937 ι ec_h0 C c k d s (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.true)

private theorem ec53842_1252_1_16940 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_5778) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15910 ι ec_h0 C c k d s ec53842_1252_1_576 ec53842_1252_1_5778 (nat_lit 1048576) (ec53842_1252_1_16912 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16958 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 17179869183)) ec53842_1252_1_10002) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15674 ι ec_h0 C c k d s ec53842_1252_1_10002 Bool.true (nat_lit 17179869183) (ec53842_1252_1_16933 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16965 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5005 ec53842_1252_1_6095) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_16856 ι ec_h0 C c k d s (ec53842_1252_1_16379 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_16968 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add (nat_lit 0) ec53842_1252_1_5778) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15905 ι ec_h0 C c k d s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_5778 (ec53842_1252_1_15906 ι ec_h0 C c k d s) (ec53842_1252_1_16912 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16969 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add (nat_lit 0) ec53842_1252_1_5778) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16968 ι ec_h0 C c k d s OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_1252_1_16970 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 442721857769029238783)) ec53842_1252_1_6073) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_6073 Bool.false (nat_lit 442721857769029238783) (ec53842_1252_1_16939 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16971 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (ec53842_1252_1_12130 k) ec53842_1252_1_6467 → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12130 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6015 ec53842_1252_1_6467) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15905 ι ec_h0 C c k d s ec53842_1252_1_945 (ec53842_1252_1_12130 k) ec53842_1252_1_6015 ec53842_1252_1_6467 (ec53842_1252_1_16938 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16986 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) ec53842_1252_1_8390 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10024 ec53842_1252_1_8390) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15678 ι ec_h0 C c k d s ec53842_1252_1_10024 ec53842_1252_1_8390 Bool.true Bool.true (ec53842_1252_1_16958 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16994 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 73786976294837878783)) ec53842_1252_1_8277) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15674 ι ec_h0 C c k d s ec53842_1252_1_8277 Bool.true (nat_lit 73786976294837878783) (ec53842_1252_1_16965 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17000 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12396 C c d) ec53842_1252_1_3021) (Nat.add ec53842_1252_1_8381 ec53842_1252_1_6223) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15911 ι ec_h0 C c k d s (ec53842_1252_1_12396 C c d) ec53842_1252_1_3021 ec53842_1252_1_8381 ec53842_1252_1_6223 (ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_5492 (ec53842_1252_1_12396 C c d) (ec53842_1252_1_15857 ι ec_h0 C c k d s) (ec53842_1252_1_15899 ι ec_h0 C c k d s)) (ec53842_1252_1_16883 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17001 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 535217884764734954932621808942363552221495295)) ec53842_1252_1_5938) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_5938 Bool.true (nat_lit 535217884764734954932621808942363552221495295) (ec53842_1252_1_16969 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17006 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real ec53842_1252_1_2752 ec53842_1252_1_576 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5152 ec53842_1252_1_4848) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15677 ι ec_h0 C c k d s ec53842_1252_1_2752 ec53842_1252_1_576 ec53842_1252_1_5152 ec53842_1252_1_4848 (ec53842_1252_1_15666 ι ec_h0 C c k d s ec53842_1252_1_535 ec53842_1252_1_2752 ec53842_1252_1_3133 (ec53842_1252_1_16711 ι ec_h0 C c k d s)) (ec53842_1252_1_16740 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17007 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5152 ec53842_1252_1_4848) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17006 ι ec_h0 C c k d s ec53842_1252_1_3977

private theorem ec53842_1252_1_17008 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15662 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12613 ι ec_h0 C c d) ec53842_1252_1_965) (Nat.add ec53842_1252_1_5222 ec53842_1252_1_4972) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15667 ι ec_h0 C c k d s (ec53842_1252_1_12613 ι ec_h0 C c d) ec53842_1252_1_965 ec53842_1252_1_5222 ec53842_1252_1_4972 (ec53842_1252_1_16712 ι ec_h0 C c k d s) (ec53842_1252_1_16750 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17032 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 171798691839)) ec53842_1252_1_7662) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15674 ι ec_h0 C c k d s ec53842_1252_1_7662 Bool.false (nat_lit 171798691839) (ec53842_1252_1_17007 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17033 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_6291 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6158 ec53842_1252_1_6291) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_6158 ec53842_1252_1_6291 Bool.true Bool.false (ec53842_1252_1_17001 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17034 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real (ec53842_1252_1_12376 k d) (ec53842_1252_1_12351 k d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6663 ec53842_1252_1_8094) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15904 ι ec_h0 C c k d s (ec53842_1252_1_12351 k d) (ec53842_1252_1_12376 k d) ec53842_1252_1_6663 ec53842_1252_1_8094 (ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_2170 (ec53842_1252_1_12351 k d) (ec53842_1252_1_13923 ι ec_h0 C c k) (ec53842_1252_1_16806 ι ec_h0 C c k d s)) (ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_4944 (ec53842_1252_1_12376 k d) (ec53842_1252_1_15628 ι ec_h0 C c k d) (ec53842_1252_1_16537 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_17036 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6663 ec53842_1252_1_8094) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17034 ι ec_h0 C c k d s (ec53842_1252_1_13404 k d)

private theorem ec53842_1252_1_17047 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12883 ι ec_h0 C c d) ec53842_1252_1_3021) (Nat.add ec53842_1252_1_8262 ec53842_1252_1_6223) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15911 ι ec_h0 C c k d s (ec53842_1252_1_12883 ι ec_h0 C c d) ec53842_1252_1_3021 ec53842_1252_1_8262 ec53842_1252_1_6223 (ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_5418 (ec53842_1252_1_12883 ι ec_h0 C c d) (ec53842_1252_1_15788 ι ec_h0 C c k d s) (ec53842_1252_1_16292 ι ec_h0 C c k d s)) (ec53842_1252_1_16883 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17054 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 6755399441055743)) ec53842_1252_1_9678) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_9678 Bool.false (nat_lit 6755399441055743) (ec53842_1252_1_17036 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17098 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_12633 ι ec_h0 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5265 ec53842_1252_1_8778) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15677 ι ec_h0 C c k d s (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_12633 ι ec_h0 C c d) ec53842_1252_1_5265 ec53842_1252_1_8778 (ec53842_1252_1_15666 ι ec_h0 C c k d s ec53842_1252_1_690 (ec53842_1252_1_12613 ι ec_h0 C c d) ec53842_1252_1_5591 (ec53842_1252_1_16699 ι ec_h0 C c k d s)) (ec53842_1252_1_15667 ι ec_h0 C c k d s (ec53842_1252_1_12183 C c d) (ec53842_1252_1_11760 ι ec_h0) ec53842_1252_1_5352 ec53842_1252_1_6750 (ec53842_1252_1_15661 ι ec_h0 C c k d s ec53842_1252_1_1019 (ec53842_1252_1_12183 C c d) (ec53842_1252_1_13079 ι ec_h0 C c d) (ec53842_1252_1_16683 ι ec_h0 C c k d s)) (ec53842_1252_1_15661 ι ec_h0 C c k d s ec53842_1252_1_3718 (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_15326 ι ec_h0 C c k d s) (ec53842_1252_1_16489 ι ec_h0 C c k d s)))

private theorem ec53842_1252_1_17099 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5265 ec53842_1252_1_8778) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17098 ι ec_h0 C c k d s (ec53842_1252_1_12552 ι ec_h0 C c d)

private theorem ec53842_1252_1_17115 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12183 C c d) (ec53842_1252_1_11760 ι ec_h0)) (Nat.add ec53842_1252_1_7763 ec53842_1252_1_6936) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15914 ι ec_h0 C c k d s (ec53842_1252_1_11760 ι ec_h0) ec53842_1252_1_7763 ec53842_1252_1_6936 (ec53842_1252_1_16680 ι ec_h0 C c k d s) (ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_2627 (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_14547 ι ec_h0 C c k d) (ec53842_1252_1_16795 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_17116 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 5242879)) ec53842_1252_1_9682) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15674 ι ec_h0 C c k d s ec53842_1252_1_9682 Bool.false (nat_lit 5242879) (ec53842_1252_1_17099 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17124 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12883 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12396 C c d) ec53842_1252_1_3021) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8248 ec53842_1252_1_9670) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15903 ι ec_h0 C c k d s (ec53842_1252_1_12883 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12396 C c d) ec53842_1252_1_3021) ec53842_1252_1_8248 ec53842_1252_1_9670 (ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_5418 (ec53842_1252_1_12883 ι ec_h0 C c d) (ec53842_1252_1_15788 ι ec_h0 C c k d s) (ec53842_1252_1_16292 ι ec_h0 C c k d s)) (ec53842_1252_1_17000 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17147 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real (ec53842_1252_1_12183 C c d) (ec53842_1252_1_12325 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7788 ec53842_1252_1_9963) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15909 ι ec_h0 C c k d s (ec53842_1252_1_12183 C c d) (ec53842_1252_1_12325 C c d) ec53842_1252_1_7788 ec53842_1252_1_9963 (ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_4294 (ec53842_1252_1_12183 C c d) (ec53842_1252_1_15537 ι ec_h0 C c k d) (ec53842_1252_1_16662 ι ec_h0 C c k d s)) (ec53842_1252_1_15911 ι ec_h0 C c k d s (ec53842_1252_1_11860 C d) (ec53842_1252_1_344 c) ec53842_1252_1_7835 ec53842_1252_1_7941 (ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_4356 (ec53842_1252_1_11860 C d) (ec53842_1252_1_15576 ι ec_h0 C c k d) (ec53842_1252_1_16633 ι ec_h0 C c k d s)) (ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_4552 (ec53842_1252_1_344 c) (ec53842_1252_1_15601 ι ec_h0 C c k d) (ec53842_1252_1_16603 ι ec_h0 C c k d s)))

private theorem ec53842_1252_1_17148 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7788 ec53842_1252_1_9963) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17147 ι ec_h0 C c k d s (ec53842_1252_1_12046 C c d)

private theorem ec53842_1252_1_17149 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_12862 ι ec_h0 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7054 ec53842_1252_1_7783) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15903 ι ec_h0 C c k d s (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_12862 ι ec_h0 C c d) ec53842_1252_1_7054 ec53842_1252_1_7783 (ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_2827 (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_14690 ι ec_h0 C c k d) (ec53842_1252_1_16788 ι ec_h0 C c k d s)) (ec53842_1252_1_15910 ι ec_h0 C c k d s (ec53842_1252_1_12613 ι ec_h0 C c d) ec53842_1252_1_7631 (nat_lit 2) (ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_4112 (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_15464 ι ec_h0 C c k d) (ec53842_1252_1_16681 ι ec_h0 C c k d s)))

private theorem ec53842_1252_1_17171 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec53842_1252_1_338 C)) (ec53842_1252_1_12009 ι ec_h0 C c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8052 ec53842_1252_1_6247) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15903 ι ec_h0 C c k d s (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec53842_1252_1_338 C)) (ec53842_1252_1_12009 ι ec_h0 C c) ec53842_1252_1_8052 ec53842_1252_1_6247 (ec53842_1252_1_15907 ι ec_h0 C c k d s (ec53842_1252_1_338 C) ec53842_1252_1_8013 (nat_lit 1048576) (ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_4823 (ec53842_1252_1_338 C) (ec53842_1252_1_15611 ι ec_h0 C c k d) (ec53842_1252_1_16571 ι ec_h0 C c k d s))) (ec53842_1252_1_16826 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17172 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 1374389534719)) ec53842_1252_1_10726) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_10726 Bool.false (nat_lit 1374389534719) (ec53842_1252_1_17148 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17173 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8052 ec53842_1252_1_6247) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17171 ι ec_h0 C c k d s (ec53842_1252_1_12005 ι ec_h0 C c (ec53842_1252_1_338 C) (ec53842_1252_1_12011 ι ec_h0 C c (ec53842_1252_1_624 c) (ec53842_1252_1_620 C) (ec53842_1252_1_11980 ι ec_h0 C c))).1

private theorem ec53842_1252_1_17184 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8850 ec53842_1252_1_9148) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15678 ι ec_h0 C c k d s ec53842_1252_1_8850 ec53842_1252_1_9148 Bool.false Bool.false (ec53842_1252_1_15674 ι ec_h0 C c k d s ec53842_1252_1_8747 Bool.false (nat_lit 17179869183) (ec53842_1252_1_15669 ι ec_h0 C c k d s (ec53842_1252_1_12351 k d) (ec53842_1252_1_12376 k d) ec53842_1252_1_6492 ec53842_1252_1_5716 (ec53842_1252_1_15666 ι ec_h0 C c k d s ec53842_1252_1_3308 (ec53842_1252_1_12351 k d) (ec53842_1252_1_15262 ι ec_h0 C c k d s) (ec53842_1252_1_16545 ι ec_h0 C c k d s)) (ec53842_1252_1_15661 ι ec_h0 C c k d s ec53842_1252_1_1873 (ec53842_1252_1_12376 k d) (ec53842_1252_1_13911 ι ec_h0 C c d) (ec53842_1252_1_16659 ι ec_h0 C c k d s)) (ec53842_1252_1_13404 k d))) (ec53842_1252_1_15674 ι ec_h0 C c k d s ec53842_1252_1_9081 Bool.false (nat_lit 17179869183) (ec53842_1252_1_15677 ι ec_h0 C c k d s (ec53842_1252_1_13689 ι ec_h0 C c d) (ec53842_1252_1_13674 ι ec_h0 C c d) ec53842_1252_1_6180 ec53842_1252_1_6860 (ec53842_1252_1_15666 ι ec_h0 C c k d s ec53842_1252_1_2765 (ec53842_1252_1_13689 ι ec_h0 C c d) (ec53842_1252_1_14731 ι ec_h0 C c k d s) (ec53842_1252_1_16590 ι ec_h0 C c k d s)) (ec53842_1252_1_15661 ι ec_h0 C c k d s ec53842_1252_1_3815 (ec53842_1252_1_13674 ι ec_h0 C c d) (ec53842_1252_1_15362 ι ec_h0 C c k d s) (ec53842_1252_1_16454 ι ec_h0 C c k d s)) (ec53842_1252_1_14814 ι ec_h0 C c d)))

private theorem ec53842_1252_1_17192 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 1310719)) ec53842_1252_1_9535) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_9535 Bool.false (nat_lit 1310719) (ec53842_1252_1_17173 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17197 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) ec53842_1252_1_11209 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10613 ec53842_1252_1_11209) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15678 ι ec_h0 C c k d s ec53842_1252_1_10613 ec53842_1252_1_11209 Bool.false Bool.false (ec53842_1252_1_17184 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17204 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_582 c) (ec53842_1252_1_12009 ι ec_h0 C c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7967 ec53842_1252_1_6247) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15903 ι ec_h0 C c k d s (ec53842_1252_1_582 c) (ec53842_1252_1_12009 ι ec_h0 C c) ec53842_1252_1_7967 ec53842_1252_1_6247 (ec53842_1252_1_15907 ι ec_h0 C c k d s (ec53842_1252_1_344 c) ec53842_1252_1_7888 (nat_lit 1048576) (ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_4552 (ec53842_1252_1_344 c) (ec53842_1252_1_15601 ι ec_h0 C c k d) (ec53842_1252_1_16603 ι ec_h0 C c k d s))) (ec53842_1252_1_16826 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17205 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7967 ec53842_1252_1_6247) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17204 ι ec_h0 C c k d s (ec53842_1252_1_12005 ι ec_h0 C c (ec53842_1252_1_344 c) (ec53842_1252_1_5769 ι ec_h0 C c (ec53842_1252_1_624 c) (ec53842_1252_1_620 C) (ec53842_1252_1_11980 ι ec_h0 C c))).1

private theorem ec53842_1252_1_17212 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_11198 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9580 ec53842_1252_1_11198) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_9580 ec53842_1252_1_11198 Bool.false Bool.true (ec53842_1252_1_17192 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17227 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 1310719)) ec53842_1252_1_9486) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_9486 Bool.false (nat_lit 1310719) (ec53842_1252_1_17205 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17228 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT (ec53842_1252_1_12360 k) (ec53842_1252_1_12146 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6241 ec53842_1252_1_8196) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15668 ι ec_h0 C c k d s (ec53842_1252_1_12360 k) (ec53842_1252_1_12146 k) ec53842_1252_1_6241 ec53842_1252_1_8196 (ec53842_1252_1_15672 ι ec_h0 C c k d s (ec53842_1252_1_12130 k) ec53842_1252_1_6097 (nat_lit 65536) (ec53842_1252_1_15666 ι ec_h0 C c k d s ec53842_1252_1_2675 (ec53842_1252_1_12130 k) (ec53842_1252_1_14595 ι ec_h0 C c k d s) (ec53842_1252_1_16615 ι ec_h0 C c k d s))) (ec53842_1252_1_16877 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17238 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6241 ec53842_1252_1_8196) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_17228 ι ec_h0 C c k d s (ec53842_1252_1_14810 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_17248 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real (ec53842_1252_1_11860 C d) (ec53842_1252_1_12012 C d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7832 ec53842_1252_1_9851) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15909 ι ec_h0 C c k d s (ec53842_1252_1_11860 C d) (ec53842_1252_1_12012 C d) ec53842_1252_1_7832 ec53842_1252_1_9851 (ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_4356 (ec53842_1252_1_11860 C d) (ec53842_1252_1_15576 ι ec_h0 C c k d) (ec53842_1252_1_16633 ι ec_h0 C c k d s)) (ec53842_1252_1_16862 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17249 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7832 ec53842_1252_1_9851) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17248 ι ec_h0 C c k d s (ec53842_1252_1_11764 C d)

private theorem ec53842_1252_1_17253 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (Nat.add (Nat.add ec53842_1252_1_11651 ec53842_1252_1_11667) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec53842_1252_1_7413) (ec53842_1252_1_5773 ec53842_1252_1_2827))))) Bool.true → ∀ (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)) (Nat.add ec53842_1252_1_11651 ec53842_1252_1_11667) s_1 → @LE.le Real Real.instLE (ec53842_1252_1_13535 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53842_1252_1_239 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11651 ec53842_1252_1_11667) (ec53842_1252_1_13535 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53842_1252_1_239 d)) (ec53842_1252_1_5773 ec53842_1252_1_2827) (Nat.mul (nat_lit 8) ec53842_1252_1_7413) (ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_2827 (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_14690 ι ec_h0 C c k d) (ec53842_1252_1_16788 ι ec_h0 C c k d s)) (ec53842_1252_1_15907 ι ec_h0 C c k d s (ec53842_1252_1_239 d) ec53842_1252_1_7413 (nat_lit 8) (ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_3471 (ec53842_1252_1_239 d) (ec53842_1252_1_15378 ι ec_h0 C c k d) (ec53842_1252_1_16749 ι ec_h0 C c k d s)))

private theorem ec53842_1252_1_17254 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (Nat.add (Nat.add ec53842_1252_1_11651 ec53842_1252_1_11667) (Nat.mul (Nat.succ (nat_lit 171798691839)) (Nat.add (Nat.mul (nat_lit 8) ec53842_1252_1_7413) (ec53842_1252_1_5773 ec53842_1252_1_2827))))) Bool.true → ∀ (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)) (Nat.add ec53842_1252_1_11651 ec53842_1252_1_11667) s_1 → @LE.le Real Real.instLE (ec53842_1252_1_13535 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53842_1252_1_239 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17253 ι ec_h0 C c k d s (nat_lit 171798691839)

private theorem ec53842_1252_1_17255 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)) (Nat.add ec53842_1252_1_11651 ec53842_1252_1_11667) s_1 → @LE.le Real Real.instLE (ec53842_1252_1_13535 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53842_1252_1_239 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17254 ι ec_h0 C c k d s (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_17256 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)) (Nat.add ec53842_1252_1_11651 ec53842_1252_1_11667) Bool.true → @LE.le Real Real.instLE (ec53842_1252_1_13535 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec53842_1252_1_239 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17255 ι ec_h0 C c k d s Bool.true

private theorem ec53842_1252_1_17260 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 1125899906842618)) ec53842_1252_1_9603) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15674 ι ec_h0 C c k d s ec53842_1252_1_9603 Bool.true (nat_lit 1125899906842618) (ec53842_1252_1_17238 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17263 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real (ec53842_1252_1_13674 ι ec_h0 C c d) (ec53842_1252_1_13672 ι ec_h0 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7138 ec53842_1252_1_7383) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15909 ι ec_h0 C c k d s (ec53842_1252_1_13674 ι ec_h0 C c d) (ec53842_1252_1_13672 ι ec_h0 C c d) ec53842_1252_1_7138 ec53842_1252_1_7383 (ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_3096 (ec53842_1252_1_13674 ι ec_h0 C c d) (ec53842_1252_1_15071 ι ec_h0 C c k d) (ec53842_1252_1_16778 ι ec_h0 C c k d s)) (ec53842_1252_1_15910 ι ec_h0 C c k d s (ec53842_1252_1_13602 ι ec_h0 C c d) ec53842_1252_1_7303 (nat_lit 10) (ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_3203 (ec53842_1252_1_13602 ι ec_h0 C c d) (ec53842_1252_1_15270 ι ec_h0 C c k d) (ec53842_1252_1_16766 ι ec_h0 C c k d s)))

private theorem ec53842_1252_1_17266 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7138 ec53842_1252_1_7383) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17263 ι ec_h0 C c k d s (ec53842_1252_1_13838 ι ec_h0 C c d)

private theorem ec53842_1252_1_17274 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 1374389534719)) ec53842_1252_1_10683) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_10683 Bool.false (nat_lit 1374389534719) (ec53842_1252_1_17249 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17275 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) ec53842_1252_1_10435 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9645 ec53842_1252_1_10435) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15678 ι ec_h0 C c k d s ec53842_1252_1_9645 ec53842_1252_1_10435 Bool.true Bool.true (ec53842_1252_1_17260 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17291 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 6755399441055743)) ec53842_1252_1_9527) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_9527 Bool.false (nat_lit 6755399441055743) (ec53842_1252_1_17266 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17293 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12883 ι ec_h0 C c d)) (ec53842_1252_1_12757 ι ec_h0 C c d ec53842_1252_1_965) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6503 ec53842_1252_1_7846) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15668 ι ec_h0 C c k d s (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12883 ι ec_h0 C c d)) (ec53842_1252_1_12757 ι ec_h0 C c d ec53842_1252_1_965) ec53842_1252_1_6503 ec53842_1252_1_7846 (ec53842_1252_1_15672 ι ec_h0 C c k d s (ec53842_1252_1_12883 ι ec_h0 C c d) ec53842_1252_1_6395 (nat_lit 65536) (ec53842_1252_1_15666 ι ec_h0 C c k d s ec53842_1252_1_2955 (ec53842_1252_1_12883 ι ec_h0 C c d) (ec53842_1252_1_15152 ι ec_h0 C c k d s) (ec53842_1252_1_16567 ι ec_h0 C c k d s))) (ec53842_1252_1_17008 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17295 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6503 ec53842_1252_1_7846) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17293 ι ec_h0 C c k d s ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.true (ec53842_1252_1_12613 ι ec_h0 C c d)).2.1 (ec53842_1252_1_12692 ι ec_h0 C c d))

private theorem ec53842_1252_1_17299 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_9541 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10703 ec53842_1252_1_9541) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_10703 ec53842_1252_1_9541 Bool.false Bool.false (ec53842_1252_1_17274 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17306 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 2621439)) ec53842_1252_1_9496) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15674 ι ec_h0 C c k d s ec53842_1252_1_9496 Bool.true (nat_lit 2621439) (ec53842_1252_1_17295 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17315 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11842 k) (ec53842_1252_1_12446 d))) (Nat.add ec53842_1252_1_6400 ec53842_1252_1_7546) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16833 ι ec_h0 C c k d s (ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_3836 (ec53842_1252_1_12446 d) (ec53842_1252_1_15431 ι ec_h0 C c k d) (ec53842_1252_1_16710 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_17330 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (ec53842_1252_1_12769 k d) ec53842_1252_1_7491 → @Eq Real (ec53842_1252_1_12769 k d) (ec53842_1252_1_12902 k d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9375 ec53842_1252_1_7491) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15904 ι ec_h0 C c k d s (ec53842_1252_1_12902 k d) (ec53842_1252_1_12769 k d) ec53842_1252_1_9375 ec53842_1252_1_7491 (ec53842_1252_1_17315 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17340 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12183 C c d) ec53842_1252_1_965) (Nat.add ec53842_1252_1_7763 ec53842_1252_1_5928) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15914 ι ec_h0 C c k d s ec53842_1252_1_965 ec53842_1252_1_7763 ec53842_1252_1_5928 (ec53842_1252_1_16680 ι ec_h0 C c k d s) (ec53842_1252_1_16940 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17342 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8558 ec53842_1252_1_5199) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15678 ι ec_h0 C c k d s ec53842_1252_1_8558 ec53842_1252_1_5199 Bool.true Bool.true (ec53842_1252_1_15674 ι ec_h0 C c k d s ec53842_1252_1_8509 Bool.true (nat_lit 4) (ec53842_1252_1_15668 ι ec_h0 C c k d s (ec53842_1252_1_12009 ι ec_h0 C c) (ec53842_1252_1_11842 k) ec53842_1252_1_5566 ec53842_1252_1_5967 (ec53842_1252_1_15666 ι ec_h0 C c k d s ec53842_1252_1_1777 (ec53842_1252_1_12009 ι ec_h0 C c) (ec53842_1252_1_13589 ι ec_h0 C c d) (ec53842_1252_1_16670 ι ec_h0 C c k d s)) (ec53842_1252_1_16644 ι ec_h0 C c k d s) (ec53842_1252_1_14249 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_15674 ι ec_h0 C c k d s ec53842_1252_1_4978 Bool.true (nat_lit 1361129467683747808043790718544706011135) (ec53842_1252_1_15668 ι ec_h0 C c k d s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_4848 (ec53842_1252_1_15676 ι ec_h0 C c k d s) (ec53842_1252_1_16740 ι ec_h0 C c k d s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))

private theorem ec53842_1252_1_17351 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) ec53842_1252_1_9201 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9525 ec53842_1252_1_9201) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15678 ι ec_h0 C c k d s ec53842_1252_1_9525 ec53842_1252_1_9201 Bool.true Bool.false (ec53842_1252_1_17342 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17356 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE ec53842_1252_1_859 (ec53842_1252_1_12446 d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5929 ec53842_1252_1_7537) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16915 ι ec_h0 C c k d s (ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_3836 (ec53842_1252_1_12446 d) (ec53842_1252_1_15431 ι ec_h0 C c k d) (ec53842_1252_1_16710 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_17395 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real (ec53842_1252_1_12351 k d) (ec53842_1252_1_12481 k d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6829 ec53842_1252_1_6724) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15904 ι ec_h0 C c k d s (ec53842_1252_1_12481 k d) (ec53842_1252_1_12351 k d) ec53842_1252_1_6829 ec53842_1252_1_6724 (ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_2546 (ec53842_1252_1_12481 k d) (ec53842_1252_1_14248 ι ec_h0 C c k d) (ec53842_1252_1_16800 ι ec_h0 C c k d s)) (ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_2170 (ec53842_1252_1_12351 k d) (ec53842_1252_1_13923 ι ec_h0 C c k) (ec53842_1252_1_16806 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_17398 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6829 ec53842_1252_1_6724) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17395 ι ec_h0 C c k d s (ec53842_1252_1_12473 k d)

private theorem ec53842_1252_1_17400 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9395 ec53842_1252_1_9738) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15678 ι ec_h0 C c k d s ec53842_1252_1_9395 ec53842_1252_1_9738 Bool.false Bool.false (ec53842_1252_1_15674 ι ec_h0 C c k d s ec53842_1252_1_9350 Bool.false (nat_lit 17179869183) (ec53842_1252_1_15677 ι ec_h0 C c k d s (ec53842_1252_1_13674 ι ec_h0 C c d) (ec53842_1252_1_13672 ι ec_h0 C c d) ec53842_1252_1_6813 ec53842_1252_1_7076 (ec53842_1252_1_15666 ι ec_h0 C c k d s ec53842_1252_1_3815 (ec53842_1252_1_13674 ι ec_h0 C c d) (ec53842_1252_1_15362 ι ec_h0 C c k d s) (ec53842_1252_1_16454 ι ec_h0 C c k d s)) (ec53842_1252_1_15679 ι ec_h0 C c k d s (ec53842_1252_1_13602 ι ec_h0 C c d) ec53842_1252_1_6963 (nat_lit 10) (ec53842_1252_1_15661 ι ec_h0 C c k d s ec53842_1252_1_4087 (ec53842_1252_1_13602 ι ec_h0 C c d) (ec53842_1252_1_15452 ι ec_h0 C c k d s) (ec53842_1252_1_16367 ι ec_h0 C c k d s))) (ec53842_1252_1_13838 ι ec_h0 C c d))) (ec53842_1252_1_17116 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17403 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12396 C c d)) (ec53842_1252_1_12269 C c d ec53842_1252_1_965) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8427 ec53842_1252_1_9361) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15905 ι ec_h0 C c k d s (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12396 C c d)) (ec53842_1252_1_12269 C c d ec53842_1252_1_965) ec53842_1252_1_8427 ec53842_1252_1_9361 (ec53842_1252_1_15907 ι ec_h0 C c k d s (ec53842_1252_1_12396 C c d) ec53842_1252_1_8376 (nat_lit 65536) (ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_5492 (ec53842_1252_1_12396 C c d) (ec53842_1252_1_15857 ι ec_h0 C c k d s) (ec53842_1252_1_15899 ι ec_h0 C c k d s))) (ec53842_1252_1_17340 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17407 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8427 ec53842_1252_1_9361) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17403 ι ec_h0 C c k d s ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.true (ec53842_1252_1_12183 C c d)).2.1 (ec53842_1252_1_12234 C c d))

private theorem ec53842_1252_1_17409 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5929 ec53842_1252_1_7537) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17356 ι ec_h0 C c k d s (ec53842_1252_1_16387 d)

private theorem ec53842_1252_1_17415 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 6755399441055743)) ec53842_1252_1_9250) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_9250 Bool.false (nat_lit 6755399441055743) (ec53842_1252_1_17398 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17424 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 1030792151039)) ec53842_1252_1_10581) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_10581 Bool.true (nat_lit 1030792151039) (ec53842_1252_1_17407 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17426 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 442721857769029238783)) ec53842_1252_1_9294) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_9294 Bool.false (nat_lit 442721857769029238783) (ec53842_1252_1_17409 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17429 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_9581 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9302 ec53842_1252_1_9581) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_9302 ec53842_1252_1_9581 Bool.false Bool.false (ec53842_1252_1_17415 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17431 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_10031 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10600 ec53842_1252_1_10031) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_10600 ec53842_1252_1_10031 Bool.true Bool.true (ec53842_1252_1_17424 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17432 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_9701 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9344 ec53842_1252_1_9701) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_9344 ec53842_1252_1_9701 Bool.false Bool.false (ec53842_1252_1_17426 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17443 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5325 ec53842_1252_1_7814) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15678 ι ec_h0 C c k d s ec53842_1252_1_5325 ec53842_1252_1_7814 Bool.false Bool.false (ec53842_1252_1_15674 ι ec_h0 C c k d s ec53842_1252_1_5054 Bool.false (nat_lit 1125899906842623) (ec53842_1252_1_15669 ι ec_h0 C c k d s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_859 (nat_lit 0) ec53842_1252_1_4975 (ec53842_1252_1_15676 ι ec_h0 C c k d s) (ec53842_1252_1_15661 ι ec_h0 C c k d s ec53842_1252_1_268 ec53842_1252_1_859 ec53842_1252_1_1693 (ec53842_1252_1_16722 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.true))) (ec53842_1252_1_17032 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17445 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_11715 ι ec_h0) (ec53842_1252_1_12009 ι ec_h0 C c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6998 ec53842_1252_1_6247) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15903 ι ec_h0 C c k d s (ec53842_1252_1_11715 ι ec_h0) (ec53842_1252_1_12009 ι ec_h0 C c) ec53842_1252_1_6998 ec53842_1252_1_6247 (ec53842_1252_1_15907 ι ec_h0 C c k d s (ec53842_1252_1_11760 ι ec_h0) ec53842_1252_1_6973 (nat_lit 1048576) (ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_2627 (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_14547 ι ec_h0 C c k d) (ec53842_1252_1_16795 ι ec_h0 C c k d s))) (ec53842_1252_1_16826 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17446 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6998 ec53842_1252_1_6247) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17445 ι ec_h0 C c k d s (ec53842_1252_1_12048 ι ec_h0 C c)

private theorem ec53842_1252_1_17456 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_12633 ι ec_h0 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7675 ec53842_1252_1_9601) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15909 ι ec_h0 C c k d s (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_12633 ι ec_h0 C c d) ec53842_1252_1_7675 ec53842_1252_1_9601 (ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_4112 (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_15464 ι ec_h0 C c k d) (ec53842_1252_1_16681 ι ec_h0 C c k d s)) (ec53842_1252_1_17115 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17457 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7675 ec53842_1252_1_9601) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17456 ι ec_h0 C c k d s (ec53842_1252_1_12552 ι ec_h0 C c d)

private theorem ec53842_1252_1_17463 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 327679)) ec53842_1252_1_9156) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_9156 Bool.false (nat_lit 327679) (ec53842_1252_1_17446 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17468 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 343597383679)) ec53842_1252_1_10564) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_10564 Bool.false (nat_lit 343597383679) (ec53842_1252_1_17457 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17471 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_8885 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9215 ec53842_1252_1_8885) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_9215 ec53842_1252_1_8885 Bool.false Bool.true (ec53842_1252_1_17463 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17472 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT (ec53842_1252_1_12009 ι ec_h0 C c) (ec53842_1252_1_12400 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6255 ec53842_1252_1_6581) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16861 ι ec_h0 C c k d s (ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_1911 (ec53842_1252_1_12400 k) (ec53842_1252_1_13507 ι ec_h0 C c k) (ec53842_1252_1_16809 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_17476 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6255 ec53842_1252_1_6581) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_17472 ι ec_h0 C c k d s (ec53842_1252_1_14780 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_17477 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_10740 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10577 ec53842_1252_1_10740) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_10577 ec53842_1252_1_10740 Bool.false Bool.false (ec53842_1252_1_17468 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17481 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_13602 ι ec_h0 C c d) (ec53842_1252_1_13010 ι ec_h0 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7323 ec53842_1252_1_9622) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15903 ι ec_h0 C c k d s (ec53842_1252_1_13602 ι ec_h0 C c d) (ec53842_1252_1_13010 ι ec_h0 C c d) ec53842_1252_1_7323 ec53842_1252_1_9622 (ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_3203 (ec53842_1252_1_13602 ι ec_h0 C c d) (ec53842_1252_1_15270 ι ec_h0 C c k d) (ec53842_1252_1_16766 ι ec_h0 C c k d s)) (ec53842_1252_1_17047 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17489 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 2949119)) ec53842_1252_1_9007) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_9007 Bool.true (nat_lit 2949119) (ec53842_1252_1_17476 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17492 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12481 k d) ec53842_1252_1_965) (Nat.add ec53842_1252_1_6775 ec53842_1252_1_5928) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15911 ι ec_h0 C c k d s (ec53842_1252_1_12481 k d) ec53842_1252_1_965 ec53842_1252_1_6775 ec53842_1252_1_5928 (ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_2546 (ec53842_1252_1_12481 k d) (ec53842_1252_1_14248 ι ec_h0 C c k d) (ec53842_1252_1_16800 ι ec_h0 C c k d s)) (ec53842_1252_1_16940 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17500 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_10784 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9065 ec53842_1252_1_10784) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_9065 ec53842_1252_1_10784 Bool.true Bool.false (ec53842_1252_1_17489 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17528 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12130 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6015 ec53842_1252_1_6467) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16971 ι ec_h0 C c k d s (ec53842_1252_1_16816 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17529 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12130 k) ec53842_1252_1_965) (Nat.add ec53842_1252_1_6467 ec53842_1252_1_5928) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15911 ι ec_h0 C c k d s (ec53842_1252_1_12130 k) ec53842_1252_1_965 ec53842_1252_1_6467 ec53842_1252_1_5928 (ec53842_1252_1_16816 ι ec_h0 C c k d s) (ec53842_1252_1_16940 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17543 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15897 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11842 k) ec53842_1252_1_965) (Nat.add ec53842_1252_1_6369 ec53842_1252_1_5928) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16829 ι ec_h0 C c k d s (ec53842_1252_1_16940 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17547 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real ec53842_1252_1_2752 ec53842_1252_1_576 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6090 ec53842_1252_1_5778) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16884 ι ec_h0 C c k d s (ec53842_1252_1_16912 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17548 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6090 ec53842_1252_1_5778) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17547 ι ec_h0 C c k d s ec53842_1252_1_3977

private theorem ec53842_1252_1_17563 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 135107988821114879)) ec53842_1252_1_8615) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_8615 Bool.false (nat_lit 135107988821114879) (ec53842_1252_1_17548 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17569 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6015 ec53842_1252_1_6467) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_17528 ι ec_h0 C c k d s (ec53842_1252_1_16379 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_17570 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_9735 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8727 ec53842_1252_1_9735) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_8727 ec53842_1252_1_9735 Bool.false Bool.false (ec53842_1252_1_17563 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17577 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 29014219670751100192948178)) ec53842_1252_1_8887) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_8887 Bool.true (nat_lit 29014219670751100192948178) (ec53842_1252_1_17569 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17578 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real (ec53842_1252_1_12769 k d) (ec53842_1252_1_12902 k d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9375 ec53842_1252_1_7491) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17330 ι ec_h0 C c k d s (ec53842_1252_1_15901 ι ec_h0 C c k d s ec53842_1252_1_3636 (ec53842_1252_1_12769 k d) (ec53842_1252_1_15400 ι ec_h0 C c k d) (ec53842_1252_1_16729 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_17580 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_10463 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8950 ec53842_1252_1_10463) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_8950 ec53842_1252_1_10463 Bool.true Bool.false (ec53842_1252_1_17577 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17599 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10024 ec53842_1252_1_8390) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_16986 ι ec_h0 C c k d s (ec53842_1252_1_16994 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17606 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9375 ec53842_1252_1_7491) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_17578 ι ec_h0 C c k d s (ec53842_1252_1_16375 ι ec_h0 C c S k genericMarker d)

private theorem ec53842_1252_1_17607 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) ec53842_1252_1_11285 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10827 ec53842_1252_1_11285) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15678 ι ec_h0 C c k d s ec53842_1252_1_10827 ec53842_1252_1_11285 Bool.true Bool.false (ec53842_1252_1_17599 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17608 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6158 ec53842_1252_1_6291) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17033 ι ec_h0 C c k d s (ec53842_1252_1_16970 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17619 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 442721857769029238783)) ec53842_1252_1_10440) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_10440 Bool.false (nat_lit 442721857769029238783) (ec53842_1252_1_17606 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17620 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8945 ec53842_1252_1_9537) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15678 ι ec_h0 C c k d s ec53842_1252_1_8945 ec53842_1252_1_9537 Bool.false Bool.true (ec53842_1252_1_15674 ι ec_h0 C c k d s ec53842_1252_1_8868 Bool.false (nat_lit 4) (ec53842_1252_1_15675 ι ec_h0 C c k d s (ec53842_1252_1_11715 ι ec_h0) (ec53842_1252_1_12009 ι ec_h0 C c) ec53842_1252_1_6846 ec53842_1252_1_5564 (ec53842_1252_1_15672 ι ec_h0 C c k d s (ec53842_1252_1_11760 ι ec_h0) ec53842_1252_1_6689 (nat_lit 1048576) (ec53842_1252_1_15666 ι ec_h0 C c k d s ec53842_1252_1_3718 (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_15326 ι ec_h0 C c k d s) (ec53842_1252_1_16489 ι ec_h0 C c k d s))) (ec53842_1252_1_15661 ι ec_h0 C c k d s ec53842_1252_1_1777 (ec53842_1252_1_12009 ι ec_h0 C c) (ec53842_1252_1_13589 ι ec_h0 C c d) (ec53842_1252_1_16670 ι ec_h0 C c k d s)) (ec53842_1252_1_12048 ι ec_h0 C c))) (ec53842_1252_1_17306 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17623 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9149 ec53842_1252_1_10913) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15678 ι ec_h0 C c k d s ec53842_1252_1_9149 ec53842_1252_1_10913 Bool.false Bool.false (ec53842_1252_1_15674 ι ec_h0 C c k d s ec53842_1252_1_9082 Bool.false (nat_lit 17179869183) (ec53842_1252_1_15669 ι ec_h0 C c k d s (ec53842_1252_1_12481 k d) (ec53842_1252_1_12351 k d) ec53842_1252_1_6611 ec53842_1252_1_6460 (ec53842_1252_1_15666 ι ec_h0 C c k d s ec53842_1252_1_3493 (ec53842_1252_1_12481 k d) (ec53842_1252_1_15291 ι ec_h0 C c k d s) (ec53842_1252_1_16524 ι ec_h0 C c k d s)) (ec53842_1252_1_15661 ι ec_h0 C c k d s ec53842_1252_1_3308 (ec53842_1252_1_12351 k d) (ec53842_1252_1_15262 ι ec_h0 C c k d s) (ec53842_1252_1_16545 ι ec_h0 C c k d s)) (ec53842_1252_1_12473 k d))) (ec53842_1252_1_17400 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17624 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) ec53842_1252_1_11123 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10778 ec53842_1252_1_11123) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15678 ι ec_h0 C c k d s ec53842_1252_1_10778 ec53842_1252_1_11123 Bool.true Bool.true (ec53842_1252_1_17620 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18075 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT (ec53842_1252_1_12973 k d) (ec53842_1252_1_12724 k d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7571 ec53842_1252_1_9011) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15905 ι ec_h0 C c k d s (ec53842_1252_1_12973 k d) (ec53842_1252_1_12724 k d) ec53842_1252_1_7571 ec53842_1252_1_9011 (ec53842_1252_1_15907 ι ec_h0 C c k d s (ec53842_1252_1_12769 k d) ec53842_1252_1_7490 (nat_lit 65536) (ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_3636 (ec53842_1252_1_12769 k d) (ec53842_1252_1_15400 ι ec_h0 C c k d) (ec53842_1252_1_16729 ι ec_h0 C c k d s))) (ec53842_1252_1_17492 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18114 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7571 ec53842_1252_1_9011) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18075 ι ec_h0 C c k d s (ec53842_1252_1_16163 k d)

private theorem ec53842_1252_1_18131 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 6755399441055743)) ec53842_1252_1_10281) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_10281 Bool.true (nat_lit 6755399441055743) (ec53842_1252_1_18114 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18142 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_11033 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10303 ec53842_1252_1_11033) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_10303 ec53842_1252_1_11033 Bool.true Bool.true (ec53842_1252_1_18131 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18249 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10703 ec53842_1252_1_9541) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17299 ι ec_h0 C c k d s (ec53842_1252_1_17227 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18257 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT (ec53842_1252_1_12598 k) (ec53842_1252_1_12436 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6713 ec53842_1252_1_8870) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15905 ι ec_h0 C c k d s (ec53842_1252_1_12598 k) (ec53842_1252_1_12436 k) ec53842_1252_1_6713 ec53842_1252_1_8870 (ec53842_1252_1_15907 ι ec_h0 C c k d s (ec53842_1252_1_12400 k) ec53842_1252_1_6554 (nat_lit 65536) (ec53842_1252_1_15895 ι ec_h0 C c k d s ec53842_1252_1_1911 (ec53842_1252_1_12400 k) (ec53842_1252_1_13507 ι ec_h0 C c k) (ec53842_1252_1_16809 ι ec_h0 C c k d s))) (ec53842_1252_1_17529 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18261 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6713 ec53842_1252_1_8870) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_18257 ι ec_h0 C c k d s (ec53842_1252_1_12539 k (ec53842_1252_1_12345 k (ec53842_1252_1_14833 ι ec_h0 C c S k genericMarker)))

private theorem ec53842_1252_1_18272 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 44)) ec53842_1252_1_10037) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_10037 Bool.true (nat_lit 44) (ec53842_1252_1_18261 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18278 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT (ec53842_1252_1_12360 k) (ec53842_1252_1_12146 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6609 ec53842_1252_1_8805) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16834 ι ec_h0 C c k d s (ec53842_1252_1_17543 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18279 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6609 ec53842_1252_1_8805) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_18278 ι ec_h0 C c k d s (ec53842_1252_1_14810 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_18281 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_11128 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10082 ec53842_1252_1_11128) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_10082 ec53842_1252_1_11128 Bool.true Bool.true (ec53842_1252_1_18272 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18286 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 442721857769029238783)) ec53842_1252_1_9994) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s ec53842_1252_1_9994 Bool.true (nat_lit 442721857769029238783) (ec53842_1252_1_18279 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18337 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10577 ec53842_1252_1_10740) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17477 ι ec_h0 C c k d s (ec53842_1252_1_17172 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18340 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9302 ec53842_1252_1_9581) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17429 ι ec_h0 C c k d s (ec53842_1252_1_17291 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18343 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_11172 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11292 ec53842_1252_1_11172) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_11292 ec53842_1252_1_11172 Bool.false Bool.false (ec53842_1252_1_18337 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18377 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8727 ec53842_1252_1_9735) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17570 ι ec_h0 C c k d s (ec53842_1252_1_17054 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18389 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9525 ec53842_1252_1_9201) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_17351 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_17443 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18391 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) ec53842_1252_1_11437 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10829 ec53842_1252_1_11437) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15678 ι ec_h0 C c k d s ec53842_1252_1_10829 ec53842_1252_1_11437 Bool.true Bool.false (ec53842_1252_1_18389 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18417 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10613 ec53842_1252_1_11209) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17197 ι ec_h0 C c k d s (ec53842_1252_1_17623 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18459 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9215 ec53842_1252_1_8885) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17471 ι ec_h0 C c k d s (ec53842_1252_1_17608 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18463 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_11154 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10653 ec53842_1252_1_11154) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_10653 ec53842_1252_1_11154 Bool.true Bool.true (ec53842_1252_1_18459 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18472 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9918 ec53842_1252_1_10857) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16864 ι ec_h0 C c k d s (ec53842_1252_1_18340 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18476 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_11515 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11246 ec53842_1252_1_11515) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_11246 ec53842_1252_1_11515 Bool.false Bool.false (ec53842_1252_1_18472 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18490 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8950 ec53842_1252_1_10463) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_17580 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_17619 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18512 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10600 ec53842_1252_1_10031) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_17431 ι ec_h0 C c k d s (ec53842_1252_1_18286 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18555 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9065 ec53842_1252_1_10784) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_17500 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_18377 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18633 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11292 ec53842_1252_1_11172) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18343 ι ec_h0 C c k d s (ec53842_1252_1_18249 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18637 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9580 ec53842_1252_1_11198) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_17212 ι ec_h0 C c k d s (ec53842_1252_1_18512 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18639 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_11370 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11374 ec53842_1252_1_11370) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_11374 ec53842_1252_1_11370 Bool.true Bool.true (ec53842_1252_1_18637 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18684 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10829 ec53842_1252_1_11437) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_18391 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_18417 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18685 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) ec53842_1252_1_11609 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11530 ec53842_1252_1_11609) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15678 ι ec_h0 C c k d s ec53842_1252_1_11530 ec53842_1252_1_11609 Bool.true Bool.true (ec53842_1252_1_18684 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18686 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10303 ec53842_1252_1_11033) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_18142 ι ec_h0 C c k d s (ec53842_1252_1_18490 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18688 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_11484 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11349 ec53842_1252_1_11484) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_11349 ec53842_1252_1_11484 Bool.true Bool.false (ec53842_1252_1_18686 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18742 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10653 ec53842_1252_1_11154) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_18463 ι ec_h0 C c k d s (ec53842_1252_1_18555 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18743 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_11604 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11419 ec53842_1252_1_11604) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_11419 ec53842_1252_1_11604 Bool.true Bool.false (ec53842_1252_1_18742 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18768 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11246 ec53842_1252_1_11515) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18476 ι ec_h0 C c k d s (ec53842_1252_1_18633 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18786 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11419 ec53842_1252_1_11604) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_18743 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_18768 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18787 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) ec53842_1252_1_11667 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11651 ec53842_1252_1_11667) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s ec53842_1252_1_11651 ec53842_1252_1_11667 Bool.true Bool.true (ec53842_1252_1_18786 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18852 :
    ∀ (k d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12077 k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 s)) :=
  fun (k d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_16171 k d s hs

private theorem ec53842_1252_1_18862 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_13535 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13555 ι ec_h0 C c d

private theorem ec53842_1252_1_18865 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d) ec53842_1252_1_62 (ec53842_1252_1_12988 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_15256 ι ec_h0 C c d

private theorem ec53842_1252_1_18866 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14094 ι ec_h0 C c d

private theorem ec53842_1252_1_18871 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14097 ι ec_h0 C c d

private theorem ec53842_1252_1_18880 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_13535 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_16501 ι ec_h0 C c d

private theorem ec53842_1252_1_18893 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14106 ι ec_h0 C c d

private theorem ec53842_1252_1_18922 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5444517870734991237192767348376622333972) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5444517870734991237192767348376622333972) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4574 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15661 ι ec_h0 C c k d s

private theorem ec53842_1252_1_18927 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15902 ι ec_h0 C c k d s

private theorem ec53842_1252_1_18934 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15663 ι ec_h0 C c k d s

private theorem ec53842_1252_1_18935 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_5286 (ec53842_1252_1_15721 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16497 ι ec_h0 C c k d s

private theorem ec53842_1252_1_18937 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2140871539058939821703489597506278540679053312) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2140871539058939821703489597506278540679053312) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5680 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15901 ι ec_h0 C c k d s

private theorem ec53842_1252_1_18946 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2140871539058939821703489597506278540679053312) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2140871539058939821703489597506278540679053312) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5680 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15895 ι ec_h0 C c k d s

private theorem ec53842_1252_1_18948 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15674 ι ec_h0 C c k d s

private theorem ec53842_1252_1_18949 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5444517870734991237192767348376622333972) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5444517870734991237192767348376622333972) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4574 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15666 ι ec_h0 C c k d s

private theorem ec53842_1252_1_18951 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15678 ι ec_h0 C c k d s

private theorem ec53842_1252_1_18952 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15908 ι ec_h0 C c k d s

private theorem ec53842_1252_1_18956 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d : Nat) ↦ ec53842_1252_1_16375 ι ec_h0 C c S k genericMarker d

private theorem ec53842_1252_1_18958 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → Not (ec53842_1252_1_46 (ec53842_1252_1_13549 ι ec_h0 C c d) s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13580 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (h : Not (ec53842_1252_1_46 (ec53842_1252_1_13549 ι ec_h0 C c d) s)) ↦ ec53842_1252_1_11918 s (ec53842_1252_1_13580 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe (ec53842_1252_1_13549 ι ec_h0 C c d) s h).1 (ec53842_1252_1_12660 k d s (ec53842_1252_1_16162 k d) (ec53842_1252_1_12385 k d s hs))

private theorem ec53842_1252_1_19046 :
    ∀ (k d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12077 k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 s)) :=
  fun (k d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_18852 k d s hs

private theorem ec53842_1252_1_19049 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18866 ι ec_h0 C c d

private theorem ec53842_1252_1_19052 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18871 ι ec_h0 C c d

private theorem ec53842_1252_1_19055 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d) ec53842_1252_1_62 (ec53842_1252_1_12988 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18865 ι ec_h0 C c d

private theorem ec53842_1252_1_19060 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_13535 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18880 ι ec_h0 C c d

private theorem ec53842_1252_1_19065 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_18893 ι ec_h0 C c d

private theorem ec53842_1252_1_19074 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2140871539058939821703489597506278540679053312) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2140871539058939821703489597506278540679053312) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5680 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18946 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19076 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18952 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19078 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18934 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19079 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18948 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19084 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) ec53842_1252_1_5286 (ec53842_1252_1_15721 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18935 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19090 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15662 ι ec_h0 C c k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18951 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19092 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5444517870734991237192767348376622333972) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5444517870734991237192767348376622333972) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4574 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18922 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19093 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15897 ι ec_h0 C c k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18927 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19095 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5444517870734991237192767348376622333972) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5444517870734991237192767348376622333972) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5444517870734991237192767348376622333972) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5444517870734991237192767348376622333972) ec53842_1252_1_4574 (ec53842_1252_1_15655 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4574 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18949 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19096 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2140871539058939821703489597506278540679053312) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2140871539058939821703489597506278540679053312) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2140871539058939821703489597506278540679053312) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2140871539058939821703489597506278540679053312) ec53842_1252_1_5680 (ec53842_1252_1_15877 ι ec_h0 C c k d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5680 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18937 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19097 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d : Nat) ↦ ec53842_1252_1_18956 ι ec_h0 C c S k genericMarker d

private theorem ec53842_1252_1_19098 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → Not (ec53842_1252_1_46 (ec53842_1252_1_13549 ι ec_h0 C c d) s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13580 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (h : Not (ec53842_1252_1_46 (ec53842_1252_1_13549 ι ec_h0 C c d) s)) ↦ ec53842_1252_1_18958 ι ec_h0 C c k d s hs h

private theorem ec53842_1252_1_19099 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_18856 ι ec_h0 C c d) (ec53842_1252_1_18902 ι ec_h0 C c d) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_13535 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec53842_1252_1_19056 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_18856 ι ec_h0 C c d) (ec53842_1252_1_18902 ι ec_h0 C c d)) ↦ ec53842_1252_1_18862 ι ec_h0 C c d (ec53842_1252_1_19056 ι ec_h0 C c d) (ec53842_1252_1_19060 ι ec_h0 C c d) h

private theorem ec53842_1252_1_19100_s841_oai :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → Not (ec53842_1252_1_46 (ec53842_1252_1_13549 ι ec_h0 C c d) s) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_18856 ι ec_h0 C c d) (ec53842_1252_1_18902 ι ec_h0 C c d) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_19059 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 3) (ec53842_1252_1_239 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (h : Not (ec53842_1252_1_46 (ec53842_1252_1_13549 ι ec_h0 C c d) s)) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_18856 ι ec_h0 C c d) (ec53842_1252_1_18902 ι ec_h0 C c d)) ↦ ec53842_1252_1_630 (ec53842_1252_1_19059 ι ec_h0 C c d) (ec53842_1252_1_239 d) (ec53842_1252_1_19060 ι ec_h0 C c d) (ec53842_1252_1_17256 ι ec_h0 C c k d s (ec53842_1252_1_18787 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_19093 ι ec_h0 C c k d s ec53842_1252_1_11562 ec53842_1252_1_11600 Bool.true Bool.true (ec53842_1252_1_18639 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_18281 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_19093 ι ec_h0 C c k d s ec53842_1252_1_10126 ec53842_1252_1_10186 Bool.false Bool.true (ec53842_1252_1_19076 ι ec_h0 C c k d s ec53842_1252_1_10093 Bool.false (nat_lit 6755399441055743) (ec53842_1252_1_15903 ι ec_h0 C c k d s (ec53842_1252_1_19031 k d) (ec53842_1252_1_11852 s) ec53842_1252_1_8055 ec53842_1252_1_8128 (ec53842_1252_1_19074 ι ec_h0 C c k d s ec53842_1252_1_4944 (ec53842_1252_1_19031 k d) (ec53842_1252_1_15628 ι ec_h0 C c k d) (ec53842_1252_1_16537 ι ec_h0 C c k d s)) (ec53842_1252_1_19096 ι ec_h0 C c k d s ec53842_1252_1_5077 (ec53842_1252_1_11852 s) (ec53842_1252_1_19070 ι ec_h0 C c k d) (ec53842_1252_1_19084 ι ec_h0 C c k d s)) (ec53842_1252_1_19046 k d s hs))) (ec53842_1252_1_19076 ι ec_h0 C c k d s ec53842_1252_1_10141 Bool.true (nat_lit 6755399441055743) (ec53842_1252_1_15905 ι ec_h0 C c k d s (ec53842_1252_1_11852 s) (ec53842_1252_1_19047 ι ec_h0 C c d) ec53842_1252_1_8150 ec53842_1252_1_8221 (ec53842_1252_1_19074 ι ec_h0 C c k d s ec53842_1252_1_5077 (ec53842_1252_1_11852 s) (ec53842_1252_1_19070 ι ec_h0 C c k d) (ec53842_1252_1_19084 ι ec_h0 C c k d s)) (ec53842_1252_1_19096 ι ec_h0 C c k d s ec53842_1252_1_5286 (ec53842_1252_1_19047 ι ec_h0 C c d) (ec53842_1252_1_15721 ι ec_h0 C c k d s) (ec53842_1252_1_16441 ι ec_h0 C c k d s)) (ec53842_1252_1_19098 ι ec_h0 C c k d s hs h)))))) (ec53842_1252_1_18688 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_19093 ι ec_h0 C c k d s ec53842_1252_1_10893 ec53842_1252_1_11281 Bool.false Bool.false (ec53842_1252_1_17432 ι ec_h0 C c k d s (ec53842_1252_1_19076 ι ec_h0 C c k d s ec53842_1252_1_9630 Bool.false (nat_lit 171798691839) (ec53842_1252_1_17149 ι ec_h0 C c k d s h_1))) (ec53842_1252_1_19093 ι ec_h0 C c k d s ec53842_1252_1_10546 ec53842_1252_1_10720 Bool.false Bool.false (ec53842_1252_1_19076 ι ec_h0 C c k d s ec53842_1252_1_10534 Bool.false (nat_lit 67553994410557439) (ec53842_1252_1_17481 ι ec_h0 C c k d s (ec53842_1252_1_19099 ι ec_h0 C c d h_1))) (ec53842_1252_1_19076 ι ec_h0 C c k d s ec53842_1252_1_10699 Bool.false (nat_lit 67553994410557439) (ec53842_1252_1_17124 ι ec_h0 C c k d s (ec53842_1252_1_627 (ec53842_1252_1_19056 ι ec_h0 C c d) (ec53842_1252_1_12183 C c d) (ec53842_1252_1_845 (ec53842_1252_1_14046 ι ec_h0 C c d) (Nat.add ec53842_1252_1_1401 ec53842_1252_1_2583) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19056 ι ec_h0 C c d) (nat_lit 0) ec53842_1252_1_795 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_19066 ι ec_h0 C c d)) (ec53842_1252_1_19065 ι ec_h0 C c d (nat_lit 1) (ec53842_1252_1_19056 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_19055 ι ec_h0 C c d)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_19066 ι ec_h0 C c d) ec53842_1252_1_1401 ec53842_1252_1_2583 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_19066 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19059 ι ec_h0 C c d) (nat_lit 0) ec53842_1252_1_1018 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_19066 ι ec_h0 C c d)) (ec53842_1252_1_19052 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_19059 ι ec_h0 C c d) (ec53842_1252_1_19061 ι ec_h0 C c d) (ec53842_1252_1_19049 ι ec_h0 C c d)) (ec53842_1252_1_19060 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_19066 ι ec_h0 C c d) (ec53842_1252_1_19059 ι ec_h0 C c d) (ec53842_1252_1_18902 ι ec_h0 C c d) ec53842_1252_1_1298 ec53842_1252_1_1267 (ec53842_1252_1_19065 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_19059 ι ec_h0 C c d) (ec53842_1252_1_19061 ι ec_h0 C c d) (ec53842_1252_1_19049 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_19066 ι ec_h0 C c d) (ec53842_1252_1_19056 ι ec_h0 C c d) ec53842_1252_1_697 (nat_lit 2) (ec53842_1252_1_19052 ι ec_h0 C c d (nat_lit 1) (ec53842_1252_1_19056 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_19055 ι ec_h0 C c d))) h_1))) (ec53842_1252_1_16920 ι ec_h0 C c k d s (ec53842_1252_1_18685 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_19090 ι ec_h0 C c k d s ec53842_1252_1_11420 ec53842_1252_1_11479 Bool.true Bool.true (ec53842_1252_1_17624 ι ec_h0 C c k d s (ec53842_1252_1_17275 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_16848 ι ec_h0 C c k d s hs (ec53842_1252_1_19079 ι ec_h0 C c k d s ec53842_1252_1_8696 Bool.true (nat_lit 17179869183) (ec53842_1252_1_15668 ι ec_h0 C c k d s (ec53842_1252_1_11852 s) (ec53842_1252_1_19047 ι ec_h0 C c d) ec53842_1252_1_5781 ec53842_1252_1_6252 (ec53842_1252_1_19095 ι ec_h0 C c k d s ec53842_1252_1_2151 (ec53842_1252_1_11852 s) (ec53842_1252_1_14231 ι ec_h0 C c k d) (ec53842_1252_1_16645 ι ec_h0 C c k d s)) (ec53842_1252_1_19092 ι ec_h0 C c k d s ec53842_1252_1_2765 (ec53842_1252_1_19047 ι ec_h0 C c d) (ec53842_1252_1_14731 ι ec_h0 C c k d s) (ec53842_1252_1_16590 ι ec_h0 C c k d s)) (ec53842_1252_1_19098 ι ec_h0 C c k d s hs h)))))) (ec53842_1252_1_17607 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_19090 ι ec_h0 C c k d s ec53842_1252_1_10271 ec53842_1252_1_10890 Bool.false Bool.false (ec53842_1252_1_19079 ι ec_h0 C c k d s ec53842_1252_1_10250 Bool.false (nat_lit 1125899906842623) (ec53842_1252_1_15669 ι ec_h0 C c k d s (ec53842_1252_1_19032 k d) (ec53842_1252_1_19042 k d) ec53842_1252_1_9125 ec53842_1252_1_7087 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_15662 ι ec_h0 C c k d s) (ec53842_1252_1_11842 k) (ec53842_1252_1_12446 d) ec53842_1252_1_5975 ec53842_1252_1_7180 (ec53842_1252_1_19095 ι ec_h0 C c k d s ec53842_1252_1_2508 (ec53842_1252_1_11842 k) (ec53842_1252_1_14432 ι ec_h0 C c k d s) (ec53842_1252_1_16628 ι ec_h0 C c k d s)) (ec53842_1252_1_19095 ι ec_h0 C c k d s ec53842_1252_1_4429 (ec53842_1252_1_12446 d) (ec53842_1252_1_19094 ι ec_h0 C c k d s) (ec53842_1252_1_19078 ι ec_h0 C c k d s))) (ec53842_1252_1_19092 ι ec_h0 C c k d s ec53842_1252_1_4295 (ec53842_1252_1_19042 k d) (ec53842_1252_1_15575 ι ec_h0 C c k d s) (ec53842_1252_1_16201 ι ec_h0 C c k d s)) (ec53842_1252_1_19097 ι ec_h0 C c S k genericMarker d))) (ec53842_1252_1_19090 ι ec_h0 C c k d s ec53842_1252_1_8905 ec53842_1252_1_9979 Bool.false Bool.false (ec53842_1252_1_19079 ι ec_h0 C c k d s ec53842_1252_1_8839 Bool.false (nat_lit 1125899906842623) (ec53842_1252_1_15675 ι ec_h0 C c k d s ec53842_1252_1_859 (ec53842_1252_1_12446 d) ec53842_1252_1_4990 ec53842_1252_1_7214 (ec53842_1252_1_19095 ι ec_h0 C c k d s ec53842_1252_1_268 ec53842_1252_1_859 ec53842_1252_1_1693 (ec53842_1252_1_16722 ι ec_h0 C c k d s)) (ec53842_1252_1_19092 ι ec_h0 C c k d s ec53842_1252_1_4429 (ec53842_1252_1_12446 d) (ec53842_1252_1_19094 ι ec_h0 C c k d s) (ec53842_1252_1_19078 ι ec_h0 C c k d s)) (ec53842_1252_1_16387 d))) (ec53842_1252_1_19079 ι ec_h0 C c k d s ec53842_1252_1_9948 Bool.false (nat_lit 171798691839) (ec53842_1252_1_16924 ι ec_h0 C c k d s (ec53842_1252_1_19099 ι ec_h0 C c d h_1))))))))))))))))))

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19100_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19100_s841_oai
