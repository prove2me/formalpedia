-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_10895_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:26:30.307484+00:00
-- url     : https://prove2.me/submissions/c57dc63f-0c7b-4955-9c5e-8cc186742cfa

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
import Definitions.hex_85.hex_5d.Def_OAIQ841OZ018
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_42.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
import Theorems.hex_7c.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_s841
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
import Theorems.hex_fb.hex_53.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_s841
import Theorems.hex_c1.hex_c2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_s841
import Theorems.hex_5d.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_s841
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_c9.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s841
import Theorems.hex_8b.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s841
import Theorems.hex_7f.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_5b.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_s841
import Theorems.hex_7a.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_48.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_splitGuard_s841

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

local infixl:65 " +ₗ " => RealTerm.add
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

private theorem pos {n d : Nat} (h : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    0 < (n : ℝ) ∧ 0 < (d : ℝ) :=
  ⟨Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1),
   Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).2)⟩

theorem K2 (b : Bool) : K b 2 1 = L b 2 := by simp [K]

private theorem Kpow (b : Bool) (n k : Nat) :
    L b ↑(n ^ k : Nat) = k ⋆ₗ K b n 1 := by
  simp [K, L_eq, Real.log_pow, RealTerm.scale, mul_div_assoc]

theorem Kproduct (b : Bool) (n k u v : Nat) (e : n.beq (u ^ k * v) = true)
    (p : ((1 : Nat).ble u && (1 : Nat).ble v) = true) :
    K b n 1 = (k ⋆ₗ K b u 1) +ₗ K b v 1 := by
  have hu : 0 < ((u ^ k : Nat):ℝ) := by rw [Nat.cast_pow]; exact pow_pos (pos p).1 _
  rw [Nat.eq_of_beq_eq_true e, K, Nat.cast_one, div_one, Nat.cast_mul, L_mul hu.ne' (pos p).2.ne', Kpow]
  simp [K, RealTerm.add]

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

private theorem ec53842_526_1_176 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec53842_526_1_202 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53842_526_1_176 (nat_lit 0)

private theorem ec53842_526_1_262 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec53842_526_1_64 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec53842_526_1_64

private theorem ec53842_526_1_316 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_526_1_202 (nat_lit 1)

private theorem ec53842_526_1_322 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec53842_526_1_202 (nat_lit 64)

private theorem ec53842_526_1_367 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec53842_526_1_222 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_370 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_375 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_381 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_412 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s ec53842_526_1_222 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_420 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_526_1_186 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_440 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s ec53842_526_1_186 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_454 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_462 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_477 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_533 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 → @LE.le Real Real.instLE ec53842_526_1_335 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335

private theorem ec53842_526_1_626 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 s ec53842_526_1_433 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_638 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_664 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_433 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_676 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1076) ec53842_526_1_433 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_750 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec53842_526_1_433) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_433 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1076) ec53842_526_1_433

private theorem ec53842_526_1_1035 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_1048 :
    @LE.le Real Real.instLE ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec53842_526_1_1053 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  ec53842_526_1_1035.1

private theorem ec53842_526_1_2354 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_1576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_526_1_1576 ec53842_526_1_335 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec53842_526_1_3041 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_526_1_2938 → @LE.le Real Real.instLE y ec53842_526_1_2938 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_526_1_2938

private theorem ec53842_526_1_3045 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_186 d) :=
  ec53842_526_1_375 ec53842_526_1_2687

private theorem ec53842_526_1_3046 :
    @LE.le Real Real.instLE ec53842_526_1_2938 ec53842_526_1_2938 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_526_1_2938

private theorem ec53842_526_1_3048 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_526_1_2938 → @LE.le Real Real.instLE x ec53842_526_1_2938 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_526_1_2938

private theorem ec53842_526_1_3055 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 ec53842_526_1_186 ec53842_526_1_2687 :=
  ec53842_526_1_440 ec53842_526_1_2687

private theorem ec53842_526_1_3056 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_186 d) :=
  ec53842_526_1_454 ec53842_526_1_2687

private theorem ec53842_526_1_3080 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_526_1_2938 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_526_1_2938) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_526_1_2938) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_526_1_2938 (nat_lit 1048576)

private theorem ec53842_526_1_3081 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2938 → @LT.lt Real Real.instLT ec53842_526_1_2938 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2938

private theorem ec53842_526_1_3114 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2938 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2938 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec53842_526_1_2938

private theorem ec53842_526_1_3127 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2938 n x → @LT.lt Real Real.instLT ec53842_526_1_2938 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec53842_526_1_2938

private theorem ec53842_526_1_3142 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_306 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3148 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3154 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_306 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3155 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_306 ec53842_526_1_2741 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3162 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3165 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_214 ec53842_526_1_2717 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3209 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_3152

private theorem ec53842_526_1_3254 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3152

private theorem ec53842_526_1_3614 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158 ec53842_526_1_673 ec53842_526_1_3158 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158

private theorem ec53842_526_1_3638 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_673 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158

private theorem ec53842_526_1_3650 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_673 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158

private theorem ec53842_526_1_3666 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158

private theorem ec53842_526_1_3678 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3651 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3651 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3651

private theorem ec53842_526_1_3683 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3651 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3651 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3651 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_3651

private theorem ec53842_526_1_3686 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3651 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3651 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3651 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3651

private theorem ec53842_526_1_3690 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3651 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3651 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_3651

private theorem ec53842_526_1_3695 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3651 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3651 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_3651

private theorem ec53842_526_1_3706 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_444 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

private theorem ec53842_526_1_3714 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3354 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3354 d t :=
  ec53842_526_1_638 ec53842_526_1_3354

private theorem ec53842_526_1_3721 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3354 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3354) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_433 d) :=
  ec53842_526_1_750 ec53842_526_1_3354

private theorem ec53842_526_1_3726 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_444 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

private theorem ec53842_526_1_3733 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3354 ec53842_526_1_433 ec53842_526_1_3354 :=
  ec53842_526_1_626 ec53842_526_1_3354

private theorem ec53842_526_1_3741 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3354 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3354) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_433 d) :=
  ec53842_526_1_664 ec53842_526_1_3354

private theorem ec53842_526_1_3746 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

private theorem ec53842_526_1_3755 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 ec53842_526_1_444 ec53842_526_1_3360 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360

private theorem ec53842_526_1_3780 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3722 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3722 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_3722

private theorem ec53842_526_1_3789 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3722 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_3722

private theorem ec53842_526_1_3796 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3722

private theorem ec53842_526_1_3800 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3731 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3731 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_3731

private theorem ec53842_526_1_3803 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3731 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3731 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3731

private theorem ec53842_526_1_3995 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3764 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3764) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  ec53842_526_1_370 ec53842_526_1_3764

private theorem ec53842_526_1_4000 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3764 ec53842_526_1_222 ec53842_526_1_3764 :=
  ec53842_526_1_412 ec53842_526_1_3764

private theorem ec53842_526_1_4001 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3764 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3764) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  ec53842_526_1_381 ec53842_526_1_3764

private theorem ec53842_526_1_4275 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3651 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_335) ec53842_526_1_892 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3651 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335)) (Nat.mul n ec53842_526_1_892) :=
  ec53842_526_1_3678 ec53842_526_1_335 ec53842_526_1_892

private theorem ec53842_526_1_4362 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125 ec53842_526_1_435 ec53842_526_1_4125 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125

private theorem ec53842_526_1_4365 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7067404288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7067404288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7067404288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_435 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125

private theorem ec53842_526_1_4367 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7067404288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7067404288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7067404288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_435 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125

private theorem ec53842_526_1_4380 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7067404288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7067404288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7067404288) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125

private theorem ec53842_526_1_4416 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4376 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4376 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_4376

private theorem ec53842_526_1_4419 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4376 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4376 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_4376

private theorem ec53842_526_1_4423 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4376 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4376 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_4376

private theorem ec53842_526_1_5108 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 ec53842_526_1_94 ec53842_526_1_926 :=
  ec53842_526_1_462 ec53842_526_1_2687 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055

private theorem ec53842_526_1_5185 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_908 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155

private theorem ec53842_526_1_5193 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_149 ec53842_526_1_898 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165

private theorem ec53842_526_1_5205 :
    @LE.le Real Real.instLE ec53842_526_1_2440 ec53842_526_1_2938 :=
  ec53842_526_1_3041 ec53842_526_1_539 ec53842_526_1_2440 ec53842_526_1_3046

private theorem ec53842_526_1_5458 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158 ec53842_526_1_401 ec53842_526_1_2324 :=
  ec53842_526_1_3666 ec53842_526_1_401 ec53842_526_1_179 ec53842_526_1_2324 ec53842_526_1_3614

private theorem ec53842_526_1_5520 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 ec53842_526_1_221 ec53842_526_1_2757 :=
  ec53842_526_1_3746 ec53842_526_1_221 ec53842_526_1_179 ec53842_526_1_2757 ec53842_526_1_3755

private theorem ec53842_526_1_5527 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3354 ec53842_526_1_216 ec53842_526_1_2776 :=
  ec53842_526_1_3714 ec53842_526_1_216 ec53842_526_1_180 ec53842_526_1_2776 ec53842_526_1_3733

private theorem ec53842_526_1_5659 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3764 ec53842_526_1_130 ec53842_526_1_1009 :=
  ec53842_526_1_477 ec53842_526_1_3764 ec53842_526_1_130 ec53842_526_1_2938 ec53842_526_1_1009 ec53842_526_1_4000

private theorem ec53842_526_1_5821 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125 ec53842_526_1_200 ec53842_526_1_3747 :=
  ec53842_526_1_4380 ec53842_526_1_200 ec53842_526_1_181 ec53842_526_1_3747 ec53842_526_1_4362

private theorem ec53842_526_1_5884 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158 ec53842_526_1_247 ec53842_526_1_1605 :=
  ec53842_526_1_3666 ec53842_526_1_247 ec53842_526_1_180 ec53842_526_1_1605 ec53842_526_1_5458

private theorem ec53842_526_1_5927 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_526_1_433 ec53842_526_1_3354 ec53842_526_1_109 ec53842_526_1_928 :=
  ec53842_526_1_3714 ec53842_526_1_109 ec53842_526_1_1638 ec53842_526_1_928 ec53842_526_1_5527

private theorem ec53842_526_1_5929 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 ec53842_526_1_141 ec53842_526_1_887 :=
  ec53842_526_1_3746 ec53842_526_1_141 ec53842_526_1_1638 ec53842_526_1_887 ec53842_526_1_5520

private theorem ec53842_526_1_6051 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158 ec53842_526_1_79 ec53842_526_1_874 :=
  ec53842_526_1_3666 ec53842_526_1_79 ec53842_526_1_181 ec53842_526_1_874 ec53842_526_1_5884

private theorem ec53842_526_1_6108 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125 ec53842_526_1_62 ec53842_526_1_826 :=
  ec53842_526_1_4380 ec53842_526_1_62 ec53842_526_1_2938 ec53842_526_1_826 ec53842_526_1_5821

private theorem ec53842_526_1_6132 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_673 (nat_lit 1)) :=
  ec53842_526_1_3650 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000)) ec53842_526_1_6051

private theorem ec53842_526_1_6331 :
    @LT.lt Real Real.instLT ec53842_526_1_1786 ec53842_526_1_505 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (Nat.add ec53842_526_1_925 ec53842_526_1_728) ec53842_526_1_1786 ec53842_526_1_505 (Nat.mul (nat_lit 10) ec53842_526_1_670) (Nat.mul (nat_lit 7) ec53842_526_1_482) (ec53842_526_1_3209 ec53842_526_1_1638 ec53842_526_1_670 (nat_lit 10) (ec53842_526_1_3142 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3254 ec53842_526_1_335 ec53842_526_1_482 (nat_lit 7) (ec53842_526_1_3154 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3152 ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_925 ec53842_526_1_728 (ec53842_526_1_3254 ec53842_526_1_1638 ec53842_526_1_651 (nat_lit 100) (ec53842_526_1_3154 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3209 ec53842_526_1_335 ec53842_526_1_385 (nat_lit 70) (ec53842_526_1_3142 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)

private theorem ec53842_526_1_6338 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 :=
  ec53842_526_1_420 ec53842_526_1_2687 (Nat.add ec53842_526_1_1044 ec53842_526_1_1525) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 (nat_lit 0) ec53842_526_1_730 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_526_1_3044) (ec53842_526_1_3045 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_3044 ec53842_526_1_1044 ec53842_526_1_1525 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_3044 ec53842_526_1_653 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3044 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_457 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_526_1_3044) (ec53842_526_1_3056 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_526_1_5108) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_526_1_3044 ec53842_526_1_515 ec53842_526_1_1576 ec53842_526_1_661 ec53842_526_1_752 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3044 ec53842_526_1_335 ec53842_526_1_418 (nat_lit 2) (ec53842_526_1_3045 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_526_1_5108)) (ec53842_526_1_3056 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055) ec53842_526_1_2354))

private theorem ec53842_526_1_6342 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (Nat.add ec53842_526_1_1028 ec53842_526_1_1618) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 (nat_lit 0) (ec53842_526_1_362 ec53842_526_1_149) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_526_1_3150) (ec53842_526_1_3148 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_3150 ec53842_526_1_1028 ec53842_526_1_1618 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_3150 ec53842_526_1_693 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_526_1_3150 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_526_1_3150) (ec53842_526_1_3162 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_526_1_5193) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3150 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_743 ec53842_526_1_843 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3150 ec53842_526_1_335 ec53842_526_1_417 (nat_lit 69) (ec53842_526_1_3148 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_526_1_5193)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_3150 ec53842_526_1_1638 ec53842_526_1_748 (nat_lit 100) (ec53842_526_1_3162 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1))

private theorem ec53842_526_1_6369 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2938 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2938 (ec53842_526_1_367 ec53842_526_1_3764 ec53842_526_1_2437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2938 (nat_lit 0) ec53842_526_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_526_1_4003) (ec53842_526_1_4001 ec53842_526_1_130 ec53842_526_1_2938 ec53842_526_1_1009 ec53842_526_1_4000) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_4003 ec53842_526_1_1032 ec53842_526_1_1550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_4003 ec53842_526_1_589 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_4003 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_526_1_4003) (ec53842_526_1_3995 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5659) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_526_1_4003 ec53842_526_1_512 ec53842_526_1_2938 ec53842_526_1_598 ec53842_526_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_4003 ec53842_526_1_335 ec53842_526_1_492 (nat_lit 1048576) (ec53842_526_1_4001 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5659)) (ec53842_526_1_3995 ec53842_526_1_130 ec53842_526_1_2938 ec53842_526_1_1009 ec53842_526_1_4000) (ec53842_526_1_3080 ec53842_526_1_335 (ec53842_526_1_3048 ec53842_526_1_539 ec53842_526_1_2440 ec53842_526_1_3046)).1)))

private theorem ec53842_526_1_6381 :
    @LT.lt Real Real.instLT ec53842_526_1_542 ec53842_526_1_344 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 503944) ec53842_526_1_444 ec53842_526_1_3360 (Nat.add ec53842_526_1_2140 ec53842_526_1_2429) ec53842_526_1_542 ec53842_526_1_344 (Nat.mul (nat_lit 20493) ec53842_526_1_719) (Nat.mul (nat_lit 12800) ec53842_526_1_1212) (ec53842_526_1_3789 ec53842_526_1_335 ec53842_526_1_719 (nat_lit 20493) (ec53842_526_1_3726 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53842_526_1_5929)) (ec53842_526_1_3796 ec53842_526_1_179 ec53842_526_1_1212 (nat_lit 12800) (ec53842_526_1_3706 ec53842_526_1_221 ec53842_526_1_179 ec53842_526_1_2757 ec53842_526_1_3755)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_3722 ec53842_526_1_2140 ec53842_526_1_2429 Bool.true Bool.false (ec53842_526_1_3780 ec53842_526_1_1891 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3722 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_929 ec53842_526_1_1123 (ec53842_526_1_3796 ec53842_526_1_335 ec53842_526_1_582 (nat_lit 69) (ec53842_526_1_3706 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53842_526_1_5929)) (ec53842_526_1_3789 ec53842_526_1_1638 ec53842_526_1_828 (nat_lit 100) (ec53842_526_1_3726 ec53842_526_1_141 ec53842_526_1_1638 ec53842_526_1_887 ec53842_526_1_5520)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1)) (ec53842_526_1_3780 ec53842_526_1_2254 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_526_1_3722 ec53842_526_1_1808 ec53842_526_1_333 ec53842_526_1_1100 ec53842_526_1_1271 (ec53842_526_1_3796 ec53842_526_1_1638 ec53842_526_1_943 (nat_lit 594) (ec53842_526_1_3706 ec53842_526_1_141 ec53842_526_1_1638 ec53842_526_1_887 ec53842_526_1_5520)) (ec53842_526_1_3789 ec53842_526_1_179 ec53842_526_1_1064 (nat_lit 256) (ec53842_526_1_3726 ec53842_526_1_221 ec53842_526_1_179 ec53842_526_1_2757 ec53842_526_1_3755)) ec53842_526_1_1053)))

private theorem ec53842_526_1_6393 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4376 (Nat.add ec53842_526_1_1001 ec53842_526_1_1269) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_4376 ec53842_526_1_564 ec53842_526_1_332 ec53842_526_1_1001 ec53842_526_1_1269 (ec53842_526_1_4423 ec53842_526_1_335 ec53842_526_1_721 (nat_lit 1173) (ec53842_526_1_4367 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7067404288)) ec53842_526_1_6108)) (ec53842_526_1_4416 ec53842_526_1_181 ec53842_526_1_1113 (nat_lit 512) (ec53842_526_1_4365 ec53842_526_1_200 ec53842_526_1_181 ec53842_526_1_3747 ec53842_526_1_4362)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 27090000) ec53842_526_1_673 ec53842_526_1_3158 (Nat.add ec53842_526_1_2564 ec53842_526_1_4691) ec53842_526_1_564 ec53842_526_1_332 (Nat.mul (nat_lit 1173) ec53842_526_1_922) (Nat.mul (nat_lit 512) ec53842_526_1_1101) (ec53842_526_1_3690 ec53842_526_1_335 ec53842_526_1_922 (nat_lit 1173) (ec53842_526_1_3638 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000)) ec53842_526_1_6051)) (ec53842_526_1_3678 ec53842_526_1_181 ec53842_526_1_1101 (nat_lit 512) (ec53842_526_1_3650 ec53842_526_1_79 ec53842_526_1_181 ec53842_526_1_874 ec53842_526_1_5884)) (nat_lit 2499) (@Eq.refl Bool Bool.true) (ec53842_526_1_3683 ec53842_526_1_2564 ec53842_526_1_4691 Bool.true Bool.true (ec53842_526_1_3695 ec53842_526_1_2391 Bool.true (nat_lit 12799) (ec53842_526_1_3686 ec53842_526_1_561 ec53842_526_1_361 ec53842_526_1_1137 ec53842_526_1_1483 (ec53842_526_1_4275 (nat_lit 69) ec53842_526_1_6132) (ec53842_526_1_3690 ec53842_526_1_180 ec53842_526_1_1306 (nat_lit 100) (ec53842_526_1_3638 ec53842_526_1_247 ec53842_526_1_180 ec53842_526_1_1605 ec53842_526_1_5458)) (ec53842_526_1_676 ec53842_526_1_3354 (Nat.add ec53842_526_1_1874 ec53842_526_1_2143) ec53842_526_1_561 ec53842_526_1_361 ec53842_526_1_942 (Nat.mul (nat_lit 100) ec53842_526_1_1162) (ec53842_526_1_3800 ec53842_526_1_335 ec53842_526_1_616 (nat_lit 69) (ec53842_526_1_3721 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53842_526_1_5927)) (ec53842_526_1_3803 ec53842_526_1_180 ec53842_526_1_1162 (nat_lit 100) (ec53842_526_1_3741 ec53842_526_1_216 ec53842_526_1_180 ec53842_526_1_2776 ec53842_526_1_3733)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_3731 ec53842_526_1_1874 ec53842_526_1_2143 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3731 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_959 ec53842_526_1_1178 (ec53842_526_1_3803 ec53842_526_1_335 ec53842_526_1_734 (nat_lit 69) (ec53842_526_1_3741 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53842_526_1_5927)) (ec53842_526_1_3800 ec53842_526_1_1638 ec53842_526_1_991 (nat_lit 100) (ec53842_526_1_3721 ec53842_526_1_109 ec53842_526_1_1638 ec53842_526_1_928 ec53842_526_1_5527)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_3731 ec53842_526_1_1967 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_526_1_3731 ec53842_526_1_1638 ec53842_526_1_180 ec53842_526_1_821 ec53842_526_1_1058 (ec53842_526_1_3741 ec53842_526_1_109 ec53842_526_1_1638 ec53842_526_1_928 ec53842_526_1_5527) (ec53842_526_1_3721 ec53842_526_1_216 ec53842_526_1_180 ec53842_526_1_2776 ec53842_526_1_3733) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec53842_526_1_3683 ec53842_526_1_2693 ec53842_526_1_3521 Bool.true Bool.false (ec53842_526_1_3695 ec53842_526_1_2554 Bool.true (nat_lit 99) (ec53842_526_1_3686 ec53842_526_1_542 ec53842_526_1_344 ec53842_526_1_1173 ec53842_526_1_1589 (ec53842_526_1_4275 (nat_lit 20493) ec53842_526_1_6132) (ec53842_526_1_3690 ec53842_526_1_179 ec53842_526_1_1448 (nat_lit 12800) (ec53842_526_1_3638 ec53842_526_1_401 ec53842_526_1_179 ec53842_526_1_2324 ec53842_526_1_3614)) ec53842_526_1_6381)) (ec53842_526_1_3695 ec53842_526_1_3415 Bool.false (nat_lit 1279999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_526_1_3651 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_347 ec53842_526_1_179) ec53842_526_1_181 ec53842_526_1_2620 ec53842_526_1_1073 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 ec53842_526_1_3651 ec53842_526_1_347 ec53842_526_1_179 ec53842_526_1_1487 ec53842_526_1_1382 (ec53842_526_1_3678 ec53842_526_1_180 ec53842_526_1_1264 (nat_lit 1) (ec53842_526_1_3650 ec53842_526_1_247 ec53842_526_1_180 ec53842_526_1_1605 ec53842_526_1_5458)) (ec53842_526_1_3650 ec53842_526_1_401 ec53842_526_1_179 ec53842_526_1_2324 ec53842_526_1_3614)) (ec53842_526_1_3638 ec53842_526_1_79 ec53842_526_1_181 ec53842_526_1_874 ec53842_526_1_5884) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)))))))

private theorem ec53842_526_1_6394 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4376 (Nat.mul (Nat.succ (nat_lit 1048575)) ec53842_526_1_2062) Bool.true :=
  ec53842_526_1_4419 ec53842_526_1_2062 Bool.true (nat_lit 1048575) ec53842_526_1_6393

private theorem ec53842_526_1_6396 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4376 ec53842_526_1_2281 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4376 (Nat.add ec53842_526_1_2265 ec53842_526_1_2281) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_4376 ec53842_526_1_2265 ec53842_526_1_2281 Bool.true Bool.false ec53842_526_1_6394

private theorem ec53842_526_1_6402 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4376 (Nat.add ec53842_526_1_2265 ec53842_526_1_2281) (Bool.or Bool.true Bool.false) :=
  ec53842_526_1_6396 (ec53842_526_1_4419 ec53842_526_1_2079 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_526_1_4376 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_181) ec53842_526_1_2938 ec53842_526_1_1308 ec53842_526_1_817 (ec53842_526_1_4423 ec53842_526_1_181 ec53842_526_1_1109 (nat_lit 1048576) (ec53842_526_1_4367 ec53842_526_1_200 ec53842_526_1_181 ec53842_526_1_3747 ec53842_526_1_4362)) (ec53842_526_1_4365 ec53842_526_1_62 ec53842_526_1_2938 ec53842_526_1_826 ec53842_526_1_5821) (ec53842_526_1_3080 ec53842_526_1_181 (ec53842_526_1_3041 ec53842_526_1_1989 ec53842_526_1_314 ec53842_526_1_5205)).1))

private theorem ec53842_526_1_6414 :
    @LT.lt Real Real.instLT ec53842_526_1_509 ec53842_526_1_2938 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 7067404288) ec53842_526_1_435 ec53842_526_1_4125 (Nat.add ec53842_526_1_2265 ec53842_526_1_2281) ec53842_526_1_509 ec53842_526_1_2938 (Nat.mul (nat_lit 2402304) ec53842_526_1_606) (ec53842_526_1_531 ec53842_526_1_62) (ec53842_526_1_4416 ec53842_526_1_335 ec53842_526_1_606 (nat_lit 2402304) (ec53842_526_1_4365 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7067404288)) ec53842_526_1_6108)) (ec53842_526_1_4367 ec53842_526_1_62 ec53842_526_1_2938 ec53842_526_1_826 ec53842_526_1_5821) (nat_lit 511) (@Eq.refl Bool Bool.true) ec53842_526_1_6402

private theorem ec53842_526_1_6435 :
    ∀ (s n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (@LT.lt Real Real.instLT (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec53842_526_1_140 s)

private theorem ec53842_526_1_6458 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_233 ec53842_526_1_6006 (ec53842_526_1_4754 (ec53842_526_1_271 ec53842_526_1_3372 ec53842_526_1_3655))) (ec53842_526_1_233 (ec53842_526_1_4751 ec53842_526_1_4657) (ec53842_526_1_4751 ec53842_526_1_5352))) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ genericMarker.1.2.1.2

private theorem ec53842_526_1_6462 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 ec53842_526_1_6006 (ec53842_526_1_4754 (ec53842_526_1_271 ec53842_526_1_3372 ec53842_526_1_3655))) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6458 s genericMarker).1

private theorem ec53842_526_1_6499 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_4754 (ec53842_526_1_271 ec53842_526_1_3372 ec53842_526_1_3655)) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6462 s genericMarker).2

private theorem ec53842_526_1_6539 :
    ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_533 B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 hB

private theorem ec53842_526_1_6543 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec53842_526_1_140 s)

private theorem ec53842_526_1_6549 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_506 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_506))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_506 → @LE.le Real Real.instLE ec53842_526_1_506 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast s) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_526_1_506 s).2

private theorem ec53842_526_1_6552 :
    ∀ (s : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6537 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6537 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6537 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (s : Nat) ↦ ec53842_526_1_316 (ec53842_526_1_6537 s)

private theorem ec53842_526_1_6555 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LE.le Real Real.instLE (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_1604 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_1604 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_526_1_1604 s) B

private theorem ec53842_526_1_6556 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6537 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6537 s))) (ec53842_526_1_6537 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_526_1_6537 s)

private theorem ec53842_526_1_6582 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_526_1_140 s) ec53842_526_1_786

private theorem ec53842_526_1_6620 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_506)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6549 s).2.1

private theorem ec53842_526_1_6623 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6537 s))) (ec53842_526_1_6537 s) :=
  fun (s : Nat) ↦ (ec53842_526_1_6556 s).2

private theorem ec53842_526_1_6624 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) :=
  fun (s : Nat) ↦ (ec53842_526_1_6582 s).1

private theorem ec53842_526_1_6651 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6746 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253) :=
  fun (s : Nat) ↦ (ec53842_526_1_6435 s ec53842_526_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 12500))).1

private theorem ec53842_526_1_6785 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_526_1_6523 s)).2.1

private theorem ec53842_526_1_6800 :
    ∀ (s : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786))))))))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6582 s).2.2.2.2

private theorem ec53842_526_1_6850 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6726 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6726 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_526_1_335)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6726 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec53842_526_1_335) :=
  fun (s : Nat) ↦ ec53842_526_1_322 (ec53842_526_1_6726 s) ec53842_526_1_335

private theorem ec53842_526_1_6859 :
    ∀ (s : Nat), (@LE.le Real Real.instLE (ec53842_526_1_6726 s) ec53842_526_1_543 → False) → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_526_1_6726 s) ec53842_526_1_543

private theorem ec53842_526_1_6867 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_526_1_6563 s) B

private theorem ec53842_526_1_6905 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_253 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6951 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253) :=
  fun (s : Nat) ↦ (ec53842_526_1_6905 s).1

private theorem ec53842_526_1_6968 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6905 s).2.1

private theorem ec53842_526_1_7028 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6800 s).2.2.2.2.2.2.1

private theorem ec53842_526_1_7145 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_3146 (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ @id (ec53842_526_1_3146 (ec53842_526_1_140 s)) (@ec53842_526_1_262 ec53842_526_1_3372 ec53842_526_1_3655 s (ec53842_526_1_6499 s genericMarker).2)

private theorem ec53842_526_1_7181 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6537 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6537 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_526_1_6537 s)).2.1 (ec53842_526_1_6746 s)

private theorem ec53842_526_1_7217 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96094800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96094800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96094800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s)

private theorem ec53842_526_1_7226 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s) ec53842_526_1_642 (ec53842_526_1_7120 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s)

private theorem ec53842_526_1_7236 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96094800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96094800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96094800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_642 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s)

private theorem ec53842_526_1_7263 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96094800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96094800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96094800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_642 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s)

private theorem ec53842_526_1_7264 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6555 s B).1 ((ec53842_526_1_6549 s).1 ec53842_526_1_6338) (ec53842_526_1_6539 B hB)

private theorem ec53842_526_1_7273 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7248 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7248 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7248 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7248 s)

private theorem ec53842_526_1_7291 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7248 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7248 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7248 s)

private theorem ec53842_526_1_7297 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7248 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7248 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7248 s)

private theorem ec53842_526_1_7299 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7248 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7248 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7248 s)

private theorem ec53842_526_1_7316 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7248 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7248 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7248 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7248 s)

private theorem ec53842_526_1_7325 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2938 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_3114 (nat_lit 2) (ec53842_526_1_140 s) (ec53842_526_1_7145 s genericMarker)

private theorem ec53842_526_1_7375 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6867 s B).1 (ec53842_526_1_6556 s).1 (ec53842_526_1_6539 B hB)

private theorem ec53842_526_1_7384 :
    ∀ (s : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → @LE.le Real Real.instLE (ec53842_526_1_6814 s) ec53842_526_1_2433) → @LT.lt Real Real.instLT ec53842_526_1_2433 (ec53842_526_1_6814 s) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → False :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543) (ec53842_526_1_6814 s) ec53842_526_1_2433

private theorem ec53842_526_1_7480 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_3081 (ec53842_526_1_140 s) ec53842_526_1_6369 (ec53842_526_1_3127 (nat_lit 3) (ec53842_526_1_140 s) (ec53842_526_1_7145 s genericMarker))

private theorem ec53842_526_1_7521 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_2938 (ec53842_526_1_6523 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_3127 (nat_lit 2) (ec53842_526_1_6523 s) (ec53842_526_1_7325 s genericMarker)

private theorem ec53842_526_1_7527 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2938 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_3114 (nat_lit 1) (ec53842_526_1_6523 s) (ec53842_526_1_7325 s genericMarker)

private theorem ec53842_526_1_7598 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_1604 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6555 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7264 s B hB)

private theorem ec53842_526_1_7667 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6867 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7375 s B hB)

private theorem ec53842_526_1_7725 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_7028 s (ec53842_526_1_6624 s (ec53842_526_1_7480 s genericMarker) ec53842_526_1_6342)

private theorem ec53842_526_1_7783 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s) ec53842_526_1_400 ec53842_526_1_3510 :=
  fun (s : Nat) ↦ ec53842_526_1_7217 s ec53842_526_1_400 (ec53842_526_1_6814 s) ec53842_526_1_3510 (ec53842_526_1_7226 s)

private theorem ec53842_526_1_7801 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6785 s (ec53842_526_1_6651 s (ec53842_526_1_3081 (ec53842_526_1_6523 s) ec53842_526_1_6369 (ec53842_526_1_7521 s genericMarker)))

private theorem ec53842_526_1_7867 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) ec53842_526_1_1492 (ec53842_526_1_7833 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s)

private theorem ec53842_526_1_7870 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3168999735389658099011939867394048100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3168999735389658099011939867394048100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1492 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s)

private theorem ec53842_526_1_7876 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3168999735389658099011939867394048100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3168999735389658099011939867394048100) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s)

private theorem ec53842_526_1_7877 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3168999735389658099011939867394048100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3168999735389658099011939867394048100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3168999735389658099011939867394048100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1492 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s)

private theorem ec53842_526_1_7882 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7868 s)

private theorem ec53842_526_1_7883 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7868 s)

private theorem ec53842_526_1_7886 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7868 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7868 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7868 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7868 s)

private theorem ec53842_526_1_7890 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_7868 s)

private theorem ec53842_526_1_7894 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7868 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7868 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7868 s)

private theorem ec53842_526_1_7895 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7868 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7868 s)

private theorem ec53842_526_1_7899 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7868 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_7868 s)

private theorem ec53842_526_1_7919 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) ec53842_526_1_335 ec53842_526_1_1546 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1546) :=
  fun (s : Nat) ↦ ec53842_526_1_7882 s ec53842_526_1_335 ec53842_526_1_1546

private theorem ec53842_526_1_7940 :
    ∀ (s : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) (ec53842_526_1_6523 s) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7868 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) y) (Nat.add k l) :=
  fun (s : Nat) ↦ ec53842_526_1_7890 s (ec53842_526_1_6523 s)

private theorem ec53842_526_1_7987 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s) ec53842_526_1_250 ec53842_526_1_1824 :=
  fun (s : Nat) ↦ ec53842_526_1_7217 s ec53842_526_1_250 ec53842_526_1_1638 ec53842_526_1_1824 (ec53842_526_1_7783 s)

private theorem ec53842_526_1_8197 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s) ec53842_526_1_24 ec53842_526_1_997 :=
  fun (s : Nat) ↦ ec53842_526_1_7217 s ec53842_526_1_24 ec53842_526_1_513 ec53842_526_1_997 (ec53842_526_1_7987 s)

private theorem ec53842_526_1_8412 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_642 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7236 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96094800)) (ec53842_526_1_8197 s)

private theorem ec53842_526_1_8417 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1912 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)

private theorem ec53842_526_1_8423 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1912 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)

private theorem ec53842_526_1_8434 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)

private theorem ec53842_526_1_8437 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_1912 (ec53842_526_1_8379 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)

private theorem ec53842_526_1_8439 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_8421 s B)

private theorem ec53842_526_1_8440 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_8421 s B)

private theorem ec53842_526_1_8441 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_8421 s B)

private theorem ec53842_526_1_8445 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_8421 s B)

private theorem ec53842_526_1_8450 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_8421 s B)

private theorem ec53842_526_1_8451 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_8421 s B)

private theorem ec53842_526_1_8452 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_8421 s B)

private theorem ec53842_526_1_8455 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_8421 s B)

private theorem ec53842_526_1_8482 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) ec53842_526_1_335 ec53842_526_1_2187 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_2187) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8455 s B ec53842_526_1_335 ec53842_526_1_2187

private theorem ec53842_526_1_8635 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) ec53842_526_1_1257 (ec53842_526_1_7691 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7876 s ec53842_526_1_1257 (ec53842_526_1_6726 s) (ec53842_526_1_7691 s) (ec53842_526_1_7867 s)

private theorem ec53842_526_1_8867 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) ec53842_526_1_1172 (ec53842_526_1_7608 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7876 s ec53842_526_1_1172 (ec53842_526_1_6523 s) (ec53842_526_1_7608 s) (ec53842_526_1_8635 s)

private theorem ec53842_526_1_8868 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1492 ec53842_526_1_1172) :=
  fun (s : Nat) ↦ ec53842_526_1_7870 s ec53842_526_1_1172 (ec53842_526_1_6523 s) (ec53842_526_1_7608 s) (ec53842_526_1_8635 s)

private theorem ec53842_526_1_8972 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) ec53842_526_1_1018 (ec53842_526_1_7546 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7876 s ec53842_526_1_1018 ec53842_526_1_2938 (ec53842_526_1_7546 s) (ec53842_526_1_8867 s)

private theorem ec53842_526_1_8975 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_1783 (ec53842_526_1_8255 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_1783 (ec53842_526_1_6726 s) (ec53842_526_1_8255 s B) (ec53842_526_1_8437 s B)

private theorem ec53842_526_1_9044 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) ec53842_526_1_747 (ec53842_526_1_7197 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7876 s ec53842_526_1_747 (ec53842_526_1_6717 s) (ec53842_526_1_7197 s) (ec53842_526_1_8972 s)

private theorem ec53842_526_1_9076 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) ec53842_526_1_426 (ec53842_526_1_6993 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7876 s ec53842_526_1_426 ec53842_526_1_1804 (ec53842_526_1_6993 s) (ec53842_526_1_9044 s)

private theorem ec53842_526_1_9113 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) ec53842_526_1_240 ec53842_526_1_2778 :=
  fun (s : Nat) ↦ ec53842_526_1_7876 s ec53842_526_1_240 (ec53842_526_1_6723 s) ec53842_526_1_2778 (ec53842_526_1_9076 s)

private theorem ec53842_526_1_9114 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_1617 (ec53842_526_1_8214 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_1617 (ec53842_526_1_6523 s) (ec53842_526_1_8214 s B) (ec53842_526_1_8975 s B)

private theorem ec53842_526_1_9131 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) ec53842_526_1_148 ec53842_526_1_793 :=
  fun (s : Nat) ↦ ec53842_526_1_7876 s ec53842_526_1_148 ec53842_526_1_1638 ec53842_526_1_793 (ec53842_526_1_9113 s)

private theorem ec53842_526_1_9142 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1492 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7870 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3168999735389658099011939867394048100)) (ec53842_526_1_9131 s)

private theorem ec53842_526_1_9164 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_1594 (ec53842_526_1_8154 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_1594 (ec53842_526_1_6510 s) (ec53842_526_1_8154 s B) (ec53842_526_1_9114 s B)

private theorem ec53842_526_1_9214 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_1494 (ec53842_526_1_8039 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_1494 (ec53842_526_1_6680 s B) (ec53842_526_1_8039 s B) (ec53842_526_1_9164 s B)

private theorem ec53842_526_1_9268 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_1300 (ec53842_526_1_7943 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_1300 (ec53842_526_1_6717 s) (ec53842_526_1_7943 s B) (ec53842_526_1_9214 s B)

private theorem ec53842_526_1_9306 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)) (ec53842_526_1_6537 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1912 ec53842_526_1_1225) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8417 s B ec53842_526_1_1225 (ec53842_526_1_6537 s) (ec53842_526_1_7864 s B) (ec53842_526_1_9268 s B)

private theorem ec53842_526_1_9307 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_1225 (ec53842_526_1_7864 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_1225 (ec53842_526_1_6537 s) (ec53842_526_1_7864 s B) (ec53842_526_1_9268 s B)

private theorem ec53842_526_1_9324 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6859 s (ec53842_526_1_7384 s (ec53842_526_1_6850 s (ec53842_526_1_3081 (ec53842_526_1_6726 s) ec53842_526_1_6369 (ec53842_526_1_3127 (nat_lit 1) (ec53842_526_1_6726 s) (ec53842_526_1_7527 s genericMarker)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 96094800) ec53842_526_1_642 (ec53842_526_1_7120 s) (Nat.add ec53842_526_1_3540 ec53842_526_1_3493) ec53842_526_1_2433 (ec53842_526_1_6814 s) (Nat.add ec53842_526_1_1148 ec53842_526_1_1389) (ec53842_526_1_775 ec53842_526_1_400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_7248 s) ec53842_526_1_513 ec53842_526_1_1774 ec53842_526_1_1148 ec53842_526_1_1389 (ec53842_526_1_7236 s ec53842_526_1_24 ec53842_526_1_513 ec53842_526_1_997 (ec53842_526_1_7987 s)) (ec53842_526_1_7299 s ec53842_526_1_1638 ec53842_526_1_1299 (nat_lit 64) (ec53842_526_1_7236 s ec53842_526_1_250 ec53842_526_1_1638 ec53842_526_1_1824 (ec53842_526_1_7783 s)))) (ec53842_526_1_7263 s ec53842_526_1_400 (ec53842_526_1_6814 s) ec53842_526_1_3510 (ec53842_526_1_7226 s)) (nat_lit 9) (@Eq.refl Bool Bool.true) (ec53842_526_1_7316 s ec53842_526_1_3540 ec53842_526_1_3493 Bool.true Bool.true (ec53842_526_1_7316 s ec53842_526_1_1515 ec53842_526_1_2577 Bool.false Bool.true (ec53842_526_1_7291 s ec53842_526_1_1322 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_7248 s) ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1089 (nat_lit 0) (ec53842_526_1_7263 s ec53842_526_1_24 ec53842_526_1_513 ec53842_526_1_997 (ec53842_526_1_7987 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_526_1_7248 s)) ec53842_526_1_1048)) (ec53842_526_1_7291 s ec53842_526_1_2307 Bool.true (nat_lit 63) (ec53842_526_1_7273 s ec53842_526_1_1786 ec53842_526_1_505 ec53842_526_1_1489 ec53842_526_1_1082 (ec53842_526_1_7297 s ec53842_526_1_1638 ec53842_526_1_1360 (nat_lit 10) (ec53842_526_1_7263 s ec53842_526_1_250 ec53842_526_1_1638 ec53842_526_1_1824 (ec53842_526_1_7783 s))) (ec53842_526_1_7299 s ec53842_526_1_335 ec53842_526_1_1015 (nat_lit 7) (ec53842_526_1_8412 s)) ec53842_526_1_6331))) (ec53842_526_1_7316 s ec53842_526_1_2573 ec53842_526_1_1369 Bool.true Bool.true (ec53842_526_1_7291 s ec53842_526_1_2316 Bool.true (nat_lit 9) (ec53842_526_1_7273 s ec53842_526_1_509 (ec53842_526_1_6814 s) ec53842_526_1_1146 ec53842_526_1_1465 (ec53842_526_1_7297 s ec53842_526_1_335 ec53842_526_1_975 (nat_lit 2402304) (ec53842_526_1_7263 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96094800)) (ec53842_526_1_8197 s))) (ec53842_526_1_7236 s ec53842_526_1_400 (ec53842_526_1_6814 s) ec53842_526_1_3510 (ec53842_526_1_7226 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 ec53842_526_1_509 ec53842_526_1_2938 (ec53842_526_1_6814 s) ec53842_526_1_6414 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 ec53842_526_1_2938 (ec53842_526_1_6814 s) (ec53842_526_1_3127 (nat_lit 0) (ec53842_526_1_6814 s) (ec53842_526_1_3114 (nat_lit 0) (ec53842_526_1_6726 s) (ec53842_526_1_7527 s genericMarker))))))) (ec53842_526_1_7291 s ec53842_526_1_1079 Bool.true (nat_lit 24022591) (ec53842_526_1_7273 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1015 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7248 s)) (ec53842_526_1_8412 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))))

private theorem ec53842_526_1_9340 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_861 (ec53842_526_1_7793 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_861 ec53842_526_1_1638 (ec53842_526_1_7793 s B) (ec53842_526_1_9307 s B)

private theorem ec53842_526_1_9373 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_715 (ec53842_526_1_7698 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_715 (ec53842_526_1_6500 s) (ec53842_526_1_7698 s B) (ec53842_526_1_9340 s B)

private theorem ec53842_526_1_9400 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_471 (ec53842_526_1_7623 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_471 (ec53842_526_1_6445 B) (ec53842_526_1_7623 s B) (ec53842_526_1_9373 s B)

private theorem ec53842_526_1_9418 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_284 (ec53842_526_1_7374 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_284 (ec53842_526_1_6760 s) (ec53842_526_1_7374 s B) (ec53842_526_1_9400 s B)

private theorem ec53842_526_1_9439 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_40 (ec53842_526_1_7184 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8434 s B ec53842_526_1_40 ec53842_526_1_335 (ec53842_526_1_7184 s B) (ec53842_526_1_9418 s B)

private theorem ec53842_526_1_9440 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1912 ec53842_526_1_40) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8417 s B ec53842_526_1_40 ec53842_526_1_335 (ec53842_526_1_7184 s B) (ec53842_526_1_9418 s B)

private theorem ec53842_526_1_9452 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_2187) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8482 s B (nat_lit 1048576) (ec53842_526_1_9440 s B)

private theorem ec53842_526_1_10115 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.add ec53842_526_1_5009 ec53842_526_1_5933) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8450 s B ec53842_526_1_5009 ec53842_526_1_5933 Bool.true Bool.false (ec53842_526_1_8450 s B ec53842_526_1_2575 ec53842_526_1_4298 Bool.true Bool.true (ec53842_526_1_8440 s B ec53842_526_1_2288 Bool.true (nat_lit 49517601571415210953015295973785389) (ec53842_526_1_8445 s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_2187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_8421 s B)) (ec53842_526_1_9440 s B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_526_1_8440 s B ec53842_526_1_4213 Bool.true (nat_lit 2) (ec53842_526_1_8445 s B ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2903 ec53842_526_1_2379 (ec53842_526_1_8451 s B ec53842_526_1_1638 ec53842_526_1_2770 (nat_lit 100) (ec53842_526_1_8423 s B ec53842_526_1_861 ec53842_526_1_1638 (ec53842_526_1_7793 s B) (ec53842_526_1_9307 s B))) (ec53842_526_1_8482 s B (nat_lit 70) (ec53842_526_1_9440 s B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))) (ec53842_526_1_8450 s B ec53842_526_1_4297 ec53842_526_1_5648 Bool.false Bool.false (ec53842_526_1_8440 s B ec53842_526_1_4216 Bool.false (nat_lit 49) (ec53842_526_1_8441 s B (ec53842_526_1_6537 s) (ec53842_526_1_6760 s) ec53842_526_1_2860 ec53842_526_1_2374 (ec53842_526_1_8423 s B ec53842_526_1_1225 (ec53842_526_1_6537 s) (ec53842_526_1_7864 s B) (ec53842_526_1_9268 s B)) (ec53842_526_1_8417 s B ec53842_526_1_284 (ec53842_526_1_6760 s) (ec53842_526_1_7374 s B) (ec53842_526_1_9400 s B)) (ec53842_526_1_6623 s))) (ec53842_526_1_8450 s B ec53842_526_1_4780 ec53842_526_1_4582 Bool.false Bool.false (ec53842_526_1_8440 s B ec53842_526_1_4747 Bool.false (nat_lit 1638399) (ec53842_526_1_8441 s B (ec53842_526_1_6724 s) (ec53842_526_1_6717 s) ec53842_526_1_3384 ec53842_526_1_2980 (ec53842_526_1_8451 s B (ec53842_526_1_6523 s) ec53842_526_1_3312 (nat_lit 25000) (ec53842_526_1_8423 s B ec53842_526_1_1617 (ec53842_526_1_6523 s) (ec53842_526_1_8214 s B) (ec53842_526_1_8975 s B))) (ec53842_526_1_8417 s B ec53842_526_1_1300 (ec53842_526_1_6717 s) (ec53842_526_1_7943 s B) (ec53842_526_1_9214 s B)) (ec53842_526_1_6968 s))) (ec53842_526_1_8440 s B ec53842_526_1_4491 Bool.false (nat_lit 49) (ec53842_526_1_8439 s B (ec53842_526_1_6510 s) (ec53842_526_1_6500 s) ec53842_526_1_3171 ec53842_526_1_2607 (ec53842_526_1_8423 s B ec53842_526_1_1594 (ec53842_526_1_6510 s) (ec53842_526_1_8154 s B) (ec53842_526_1_9114 s B)) (ec53842_526_1_8417 s B ec53842_526_1_715 (ec53842_526_1_6500 s) (ec53842_526_1_7698 s B) (ec53842_526_1_9340 s B)) (ec53842_526_1_6620 s)))))

private theorem ec53842_526_1_10125 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) ec53842_526_1_6276 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.add ec53842_526_1_6117 ec53842_526_1_6276) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8450 s B ec53842_526_1_6117 ec53842_526_1_6276 Bool.true Bool.true (ec53842_526_1_10115 s B)

private theorem ec53842_526_1_10132 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.add ec53842_526_1_5131 ec53842_526_1_5869) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8450 s B ec53842_526_1_5131 ec53842_526_1_5869 Bool.true Bool.true (ec53842_526_1_8440 s B ec53842_526_1_5097 Bool.true (nat_lit 24) (ec53842_526_1_8445 s B (ec53842_526_1_6877 s) (ec53842_526_1_6668 s) ec53842_526_1_3135 ec53842_526_1_4206 (ec53842_526_1_8451 s B (ec53842_526_1_6717 s) ec53842_526_1_3021 (nat_lit 65536) (ec53842_526_1_8423 s B ec53842_526_1_1300 (ec53842_526_1_6717 s) (ec53842_526_1_7943 s B) (ec53842_526_1_9214 s B))) (ec53842_526_1_8452 s B (ec53842_526_1_6537 s) ec53842_526_1_512 ec53842_526_1_2834 ec53842_526_1_2347 (ec53842_526_1_9306 s B) (ec53842_526_1_9452 s B)) (ec53842_526_1_7181 s))) (ec53842_526_1_8450 s B ec53842_526_1_4808 ec53842_526_1_5309 Bool.false Bool.true (ec53842_526_1_8440 s B ec53842_526_1_4768 Bool.false (nat_lit 49) (ec53842_526_1_8441 s B (ec53842_526_1_7044 s B) (ec53842_526_1_6946 s B) ec53842_526_1_4011 ec53842_526_1_2078 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_526_1_8421 s B) (ec53842_526_1_6760 s) (ec53842_526_1_6445 B) ec53842_526_1_2341 ec53842_526_1_2491 (ec53842_526_1_8423 s B ec53842_526_1_284 (ec53842_526_1_6760 s) (ec53842_526_1_7374 s B) (ec53842_526_1_9400 s B)) (ec53842_526_1_8423 s B ec53842_526_1_471 (ec53842_526_1_6445 B) (ec53842_526_1_7623 s B) (ec53842_526_1_9373 s B))) (ec53842_526_1_8417 s B (nat_lit 1) (ec53842_526_1_6946 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 198070406285660843994597457926556200)) (ec53842_526_1_9439 s B)) (ec53842_526_1_7667 s B hB))) (ec53842_526_1_8440 s B ec53842_526_1_5273 Bool.true (nat_lit 40959999999) (ec53842_526_1_8445 s B (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3469 ec53842_526_1_4461 (ec53842_526_1_8451 s B (ec53842_526_1_6726 s) ec53842_526_1_3422 (nat_lit 65536) (ec53842_526_1_8423 s B ec53842_526_1_1783 (ec53842_526_1_6726 s) (ec53842_526_1_8255 s B) (ec53842_526_1_8437 s B))) (ec53842_526_1_8452 s B (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_3320 ec53842_526_1_2347 (ec53842_526_1_8417 s B ec53842_526_1_1617 (ec53842_526_1_6523 s) (ec53842_526_1_8214 s B) (ec53842_526_1_8975 s B)) (ec53842_526_1_9452 s B)) (ec53842_526_1_7801 s genericMarker))))

private theorem ec53842_526_1_10143 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) ec53842_526_1_6071 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.add ec53842_526_1_6102 ec53842_526_1_6071) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8450 s B ec53842_526_1_6102 ec53842_526_1_6071 Bool.true Bool.true (ec53842_526_1_10132 s genericMarker B hB)

private theorem ec53842_526_1_10883 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) ec53842_526_1_1594 (ec53842_526_1_8154 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9164 s B

private theorem ec53842_526_1_10884 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8452 s B

private theorem ec53842_526_1_10885 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_9324 s genericMarker

private theorem ec53842_526_1_10887 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1912 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8417 s B

private theorem ec53842_526_1_10888 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 198070406285660843994597457926556200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 198070406285660843994597457926556200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 198070406285660843994597457926556200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1912 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8423 s B

private theorem ec53842_526_1_10891 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8421 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8451 s B

private theorem ec53842_526_1_10892 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8450 s B

private theorem ec53842_526_1_10893 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8421 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8440 s B

private theorem ec53842_526_1_10894 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ec53842_526_1_6827 s B (ec53842_526_1_6644 s B) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (h : ec53842_526_1_6827 s B (ec53842_526_1_6644 s B)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 3168999735389658099011939867394048100) ec53842_526_1_1492 (ec53842_526_1_7833 s) (Nat.add ec53842_526_1_5759 ec53842_526_1_6135) (ec53842_526_1_7886 s ec53842_526_1_5759 ec53842_526_1_6135 Bool.true Bool.true (ec53842_526_1_7886 s ec53842_526_1_4712 ec53842_526_1_5074 Bool.true Bool.true (ec53842_526_1_7886 s ec53842_526_1_4010 ec53842_526_1_1842 Bool.true Bool.true (ec53842_526_1_7894 s ec53842_526_1_3914 Bool.true (nat_lit 24) (ec53842_526_1_7895 s ec53842_526_1_2938 (ec53842_526_1_6523 s) ec53842_526_1_2213 ec53842_526_1_2310 (ec53842_526_1_7877 s ec53842_526_1_1018 ec53842_526_1_2938 (ec53842_526_1_7546 s) (ec53842_526_1_8867 s)) (ec53842_526_1_8868 s) (ec53842_526_1_7521 s genericMarker))) (ec53842_526_1_7894 s ec53842_526_1_1615 Bool.true (nat_lit 792249933847414524022869076850769919) (ec53842_526_1_7895 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7868 s)) (ec53842_526_1_9142 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec53842_526_1_7886 s ec53842_526_1_3353 ec53842_526_1_4009 Bool.true Bool.false (ec53842_526_1_7894 s ec53842_526_1_3232 Bool.true (nat_lit 262143) (ec53842_526_1_7895 s ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_1743 ec53842_526_1_1635 (ec53842_526_1_7883 s ec53842_526_1_1638 ec53842_526_1_1705 (nat_lit 100) (ec53842_526_1_7877 s ec53842_526_1_148 ec53842_526_1_1638 ec53842_526_1_793 (ec53842_526_1_9113 s))) (ec53842_526_1_7919 s (nat_lit 70) (ec53842_526_1_9142 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)) (ec53842_526_1_7894 s ec53842_526_1_3896 Bool.false (nat_lit 26214399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_7868 s) (ec53842_526_1_6724 s) (ec53842_526_1_6717 s) ec53842_526_1_2473 ec53842_526_1_2053 (ec53842_526_1_7883 s (ec53842_526_1_6523 s) ec53842_526_1_2404 (nat_lit 25000) (ec53842_526_1_7877 s ec53842_526_1_1172 (ec53842_526_1_6523 s) (ec53842_526_1_7608 s) (ec53842_526_1_8635 s))) (ec53842_526_1_7870 s ec53842_526_1_747 (ec53842_526_1_6717 s) (ec53842_526_1_7197 s) (ec53842_526_1_8972 s)) (ec53842_526_1_6968 s))))) (ec53842_526_1_7886 s ec53842_526_1_5464 ec53842_526_1_5830 Bool.true Bool.true (ec53842_526_1_7886 s ec53842_526_1_3868 ec53842_526_1_4757 Bool.false Bool.true (ec53842_526_1_7894 s ec53842_526_1_3711 Bool.false (nat_lit 24) (ec53842_526_1_7899 s ec53842_526_1_1905 ec53842_526_1_2938 ec53842_526_1_2056 ec53842_526_1_2259 (ec53842_526_1_7883 s ec53842_526_1_1804 ec53842_526_1_1948 (nat_lit 1048576) (ec53842_526_1_7877 s ec53842_526_1_426 ec53842_526_1_1804 (ec53842_526_1_6993 s) (ec53842_526_1_9044 s))) (ec53842_526_1_7870 s ec53842_526_1_1018 ec53842_526_1_2938 (ec53842_526_1_7546 s) (ec53842_526_1_8867 s)) (ec53842_526_1_3080 ec53842_526_1_1804 (ec53842_526_1_3048 ec53842_526_1_1989 ec53842_526_1_314 ec53842_526_1_5205)).1)) (ec53842_526_1_7894 s ec53842_526_1_4711 Bool.true (nat_lit 655333785574) (ec53842_526_1_7895 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_2653 ec53842_526_1_3572 (ec53842_526_1_7883 s (ec53842_526_1_6726 s) ec53842_526_1_2519 (nat_lit 65536) (ec53842_526_1_7877 s ec53842_526_1_1257 (ec53842_526_1_6726 s) (ec53842_526_1_7691 s) (ec53842_526_1_7867 s))) (ec53842_526_1_7940 s ec53842_526_1_512 ec53842_526_1_2310 ec53842_526_1_1674 (ec53842_526_1_8868 s) (ec53842_526_1_7919 s (nat_lit 1048576) (ec53842_526_1_9142 s))) (ec53842_526_1_7801 s genericMarker)))) (ec53842_526_1_7886 s ec53842_526_1_4589 ec53842_526_1_5342 Bool.false Bool.true (ec53842_526_1_7894 s ec53842_526_1_4500 Bool.false (nat_lit 26214399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_7868 s) (ec53842_526_1_6723 s) (ec53842_526_1_6631 s) ec53842_526_1_1815 ec53842_526_1_3754 (ec53842_526_1_7877 s ec53842_526_1_240 (ec53842_526_1_6723 s) ec53842_526_1_2778 (ec53842_526_1_9076 s)) (ec53842_526_1_7940 s ec53842_526_1_1804 ec53842_526_1_2310 ec53842_526_1_1867 (ec53842_526_1_8868 s) (ec53842_526_1_7870 s ec53842_526_1_426 ec53842_526_1_1804 (ec53842_526_1_6993 s) (ec53842_526_1_9044 s))) (ec53842_526_1_7725 s genericMarker))) (ec53842_526_1_7886 s ec53842_526_1_3797 ec53842_526_1_4413 Bool.true Bool.false (ec53842_526_1_7894 s ec53842_526_1_3644 Bool.true (nat_lit 42947954971443199) (ec53842_526_1_7895 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_1625 ec53842_526_1_2479 (ec53842_526_1_7883 s ec53842_526_1_335 ec53842_526_1_1587 (nat_lit 18446744073709551616) (ec53842_526_1_7877 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3168999735389658099011939867394048100)) (ec53842_526_1_9131 s))) (ec53842_526_1_7870 s ec53842_526_1_1257 (ec53842_526_1_6726 s) (ec53842_526_1_7691 s) (ec53842_526_1_7867 s)) (ec53842_526_1_10885 s genericMarker))) (ec53842_526_1_7894 s ec53842_526_1_4326 Bool.false (nat_lit 26214399) (ec53842_526_1_7899 s (ec53842_526_1_6717 s) (ec53842_526_1_6887 s) ec53842_526_1_2043 ec53842_526_1_3291 (ec53842_526_1_7877 s ec53842_526_1_747 (ec53842_526_1_6717 s) (ec53842_526_1_7197 s) (ec53842_526_1_8972 s)) (ec53842_526_1_7890 s (ec53842_526_1_6723 s) ec53842_526_1_1796 ec53842_526_1_1764 ec53842_526_1_1758 (ec53842_526_1_7870 s ec53842_526_1_240 (ec53842_526_1_6723 s) ec53842_526_1_2778 (ec53842_526_1_9076 s)) (ec53842_526_1_7882 s ec53842_526_1_1638 ec53842_526_1_1690 (nat_lit 1) (ec53842_526_1_7870 s ec53842_526_1_148 ec53842_526_1_1638 ec53842_526_1_793 (ec53842_526_1_9113 s)))) (ec53842_526_1_6552 s (ec53842_526_1_6500 s) (ec53842_526_1_6951 s (ec53842_526_1_7480 s genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 198070406285660843994597457926556200) ec53842_526_1_1912 (ec53842_526_1_8379 s B) (Nat.add ec53842_526_1_6117 ec53842_526_1_6276) (ec53842_526_1_6537 s) (ec53842_526_1_6663 s) ec53842_526_1_2834 (Nat.mul (nat_lit 2) ec53842_526_1_2648) (ec53842_526_1_9306 s B) (ec53842_526_1_10891 s B (ec53842_526_1_6500 s) ec53842_526_1_2648 (nat_lit 2) (ec53842_526_1_10888 s B ec53842_526_1_715 (ec53842_526_1_6500 s) (ec53842_526_1_7698 s B) (ec53842_526_1_9340 s B))) (nat_lit 24) (@Eq.refl Bool Bool.true) Bool.true (ec53842_526_1_10125 s B (ec53842_526_1_10143 s genericMarker B hB (ec53842_526_1_10892 s B ec53842_526_1_5235 ec53842_526_1_5743 Bool.false Bool.true (ec53842_526_1_10893 s B ec53842_526_1_5189 Bool.false (nat_lit 49) (ec53842_526_1_8439 s B (ec53842_526_1_10889 s B) (ec53842_526_1_6840 s B) ec53842_526_1_3140 ec53842_526_1_4468 (ec53842_526_1_10888 s B ec53842_526_1_1494 (ec53842_526_1_10889 s B) (ec53842_526_1_10886 s B) (ec53842_526_1_10883 s B)) (ec53842_526_1_10884 s B (ec53842_526_1_6510 s) (ec53842_526_1_6445 B) ec53842_526_1_3230 ec53842_526_1_2546 (ec53842_526_1_10887 s B ec53842_526_1_1594 (ec53842_526_1_6510 s) (ec53842_526_1_8154 s B) (ec53842_526_1_9114 s B)) (ec53842_526_1_10887 s B ec53842_526_1_471 (ec53842_526_1_6445 B) (ec53842_526_1_7623 s B) (ec53842_526_1_9373 s B))) (ec53842_526_1_7598 s B hB))) (ec53842_526_1_10892 s B ec53842_526_1_4579 ec53842_526_1_5084 Bool.true Bool.false (ec53842_526_1_10893 s B ec53842_526_1_4521 Bool.true (nat_lit 2684354559999999) (ec53842_526_1_8445 s B ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2401 ec53842_526_1_3397 (ec53842_526_1_10891 s B ec53842_526_1_335 ec53842_526_1_2206 (nat_lit 18446744073709551616) (ec53842_526_1_10888 s B ec53842_526_1_40 ec53842_526_1_335 (ec53842_526_1_7184 s B) (ec53842_526_1_9418 s B))) (ec53842_526_1_10887 s B ec53842_526_1_1783 (ec53842_526_1_6726 s) (ec53842_526_1_8255 s B) (ec53842_526_1_8437 s B)) (ec53842_526_1_10885 s genericMarker))) (ec53842_526_1_10893 s B ec53842_526_1_5043 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_8421 s B) (ec53842_526_1_10890 s B) (ec53842_526_1_6784 s B ec53842_526_1_1731) ec53842_526_1_2094 ec53842_526_1_4571 (ec53842_526_1_10888 s B (nat_lit 1) (ec53842_526_1_10890 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 198070406285660843994597457926556200)) (ec53842_526_1_9439 s B)) (ec53842_526_1_10884 s B (ec53842_526_1_10889 s B) ec53842_526_1_1731 ec53842_526_1_3139 ec53842_526_1_2861 (ec53842_526_1_10887 s B ec53842_526_1_1494 (ec53842_526_1_10889 s B) (ec53842_526_1_10886 s B) (ec53842_526_1_10883 s B)) (ec53842_526_1_8455 s B ec53842_526_1_1638 ec53842_526_1_2771 (nat_lit 6) (ec53842_526_1_10887 s B ec53842_526_1_861 ec53842_526_1_1638 (ec53842_526_1_7793 s B) (ec53842_526_1_9307 s B)))) (ec53842_526_1_202 (nat_lit 6) (ec53842_526_1_6802 s B) (ec53842_526_1_6486 s B) (ec53842_526_1_7375 s B hB) h))))))))))))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_10895_s841_oai :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → (@LT.lt Real Real.instLT (ec53842_526_1_6644 s B) (ec53842_526_1_6802 s B) → False) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard_s841 (ec53842_526_1_6802 s B) (ec53842_526_1_6644 s B) (ec53842_526_1_10894 s genericMarker B hB)

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_10895_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_10895_s841_oai
