-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.M_quota_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:40:48.589625+00:00
-- url     : https://prove2.me/submissions/31dd7fbc-2392-4895-8279-f8e4abca397a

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
import Definitions.hex_3c.hex_f0.Def_OAIQ841OZ015
import Theorems.hex_da.hex_5d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_s841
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
import Theorems.hex_d2.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_s841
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
import Theorems.hex_91.hex_28.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_mul_rules_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_41.hex_e8.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale_s841
import Theorems.hex_e6.hex_a3.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_format_aux_s841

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
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem weak_le (b : Bool) (x y : ℝ) (h : x ≤ y) (hx : 0 ≤ x) (hy : 0 ≤ L b y) :
    L b x ≤ L b y := by
  rcases hx.eq_or_lt with e|p
  · simpa [← e, L_eq] using hy
  · exact L_le p h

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

theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]
theorem right (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale y 1 s n d) :
    Scale (x * y) x s n d := by rw [mul_comm]; exact left _ _ _ _ _ h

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

section Natural
variable (m n : ℕ)

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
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

theorem natLe (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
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
-- module Solutions.OAIQ841OZ.Transcendence_Shared_PolyAction_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.PolyAction.Mon.homogEquiv_apply _root_.OAI.NumberTheory.Transcendence.PolyAction.affMat_one _root_.OAI.NumberTheory.Transcendence.PolyAction.evalVec_apply_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution matrices

For fixed input and output lists of monomials, a polynomial substitution defines
a matrix. Rows correspond to output monomials, columns to input monomials; entries
are coefficients. Thus matrices act covariantly on evaluation columns (when closed
on the chosen lists). Affine specialization `affMat` indexes all monomials with a
total degree cutoff. We use ordinary monomials, not divided by factorials; for
instance the evaluation column always has coefficient 1 in degree zero.

This file has definitions and basics of the index `Mon`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ : Type*} {d : ℕ}

namespace Mon

theorem apply_le (m : Mon σ d) (i : σ) : m.val i ≤ d :=
  (Finsupp.le_degree i m.val).trans m.le

theorem card_le (σ : Type*) [Fintype σ] (d : ℕ) :
    Fintype.card (Mon σ d) ≤ (d + 1) ^ Fintype.card σ := by
  classical
  let f (m : Mon σ d) (i : σ) : Fin (d+1) := ⟨m.val i, Nat.lt_succ_iff.mpr (m.apply_le i)⟩
  have hf : Function.Injective f := by
    intro x y h; ext i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective f hf

end Mon

open MvPolynomial

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

omit [Big e] in
lemma mem_card :
    Fintype.card e.Memory = 2 * Fintype.card e.B := by
  rw [Fintype.card_sum, two_mul]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma format_mon (X : Type) [Fintype X] {d : ℕ} (hd : d ≤ e.deg)
    (hm : Fintype.card X ≤ 3 * e.s) :
    (Fintype.card (Mon X d) : ℝ) ≤ exp ((e.s:ℝ)^3) * (e.k:ℝ)^Fintype.card X := by
  calc
    _ ≤ (d + 1 : ℝ)^Fintype.card X := by exact_mod_cast Mon.card_le X d
    _ ≤ (e.deg + 1 : ℝ)^Fintype.card X := by gcongr
    _ ≤ _ := (e.format_aux_s841 _ hm).trans (by gcongr; exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) fun (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (nat_lit 1))) (Nat.add (Nat.mul (Nat.succ (nat_lit 1)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))))) (Nat.add (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (nat_lit 1))) (Nat.add (Nat.mul (Nat.succ (nat_lit 1)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))))) (Nat.add (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (nat_lit 1)))) Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)))) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))))))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.true (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) ((by decide +kernel))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))))) (Nat.mul (Nat.succ (nat_lit 1)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))))) (Nat.add (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (nat_lit 1))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)))) Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)))) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)))) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) Bool.false (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Inv.inv Real Real.instInv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2)))))))) ((by decide +kernel)))))

private theorem ec99905_6225_1_5 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0

private theorem ec99905_6225_1_22 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_6225_1_5 e ec_h0).2

private theorem ec99905_6225_1_23 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_6225_1_5 e ec_h0).1

private theorem ec99905_6225_1_24 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_6225_1_22 e ec_h0).2

private theorem ec99905_6225_1_25 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_6225_1_22 e ec_h0).1

private theorem ec99905_6225_1_39 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_6225_1_90 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_6225_1_57 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_6225_1_57 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_6225_1_57 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_6225_1_57 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_6225_1_57 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_57 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_6225_1_57 e) → @LE.le Real Real.instLE (ec99905_6225_1_57 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_6225_1_57 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_6225_1_57 e)

private theorem ec99905_6225_1_100 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_6225_1_80 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_6225_1_80 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec99905_6225_1_80

private theorem ec99905_6225_1_103 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec99905_6225_1_87 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec99905_6225_1_87 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 ec99905_6225_1_87

private theorem ec99905_6225_1_142 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 405) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))

private theorem ec99905_6225_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_6225_1_57 e) ec99905_6225_1_34) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_6225_1_57 e) ec99905_6225_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1

private theorem ec99905_6225_1_173 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_6225_1_54) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_3 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_6225_1_54 (ec99905_6225_1_3 e) (ec99905_6225_1_24 e ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_6225_1_174 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_6225_1_55 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_6225_1_55 e) ec99905_6225_1_35)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_6225_1_55 e) ec99905_6225_1_35)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_6225_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_55 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_6225_1_55 e) → @LE.le Real Real.instLE (ec99905_6225_1_55 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_6225_1_55 e) ec99905_6225_1_35) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_6225_1_55 e) ec99905_6225_1_35 ((by decide +kernel))).2

private theorem ec99905_6225_1_175 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_6225_1_57 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_6225_1_57 e) ec99905_6225_1_34)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_6225_1_57 e) ec99905_6225_1_34)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_6225_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_57 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_6225_1_57 e) → @LE.le Real Real.instLE (ec99905_6225_1_57 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_6225_1_57 e) ec99905_6225_1_34) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_6225_1_90 e ec99905_6225_1_34 ((by decide +kernel))).2

private theorem ec99905_6225_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_6225_1_55 e) ec99905_6225_1_35)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_6225_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_55 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_6225_1_174 e).2.1

private theorem ec99905_6225_1_184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_6225_1_57 e) ec99905_6225_1_34)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_6225_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_57 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_6225_1_175 e).2.1

private theorem ec99905_6225_1_198 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_6225_1_192)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_6225_1_192)) ec99905_6225_1_192) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_6225_1_192

private theorem ec99905_6225_1_200 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_6225_1_192) :=
  ec99905_6225_1_198.1

private theorem ec99905_6225_1_228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_6225_1_226 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_6225_1_226 e))) (ec99905_6225_1_226 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_6225_1_226 e)

private theorem ec99905_6225_1_233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_6225_1_226 e))) (ec99905_6225_1_226 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_6225_1_228 e).2

private theorem ec99905_6225_1_234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_6225_1_226 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_6225_1_228 e).1

private theorem ec99905_6225_1_259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_6225_1_222 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_6225_1_3 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6225_1_222 e) (ec99905_6225_1_3 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_6225_1_222 e) → @LT.lt Real Real.instLT (ec99905_6225_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6225_1_222 e) (ec99905_6225_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_6225_1_222 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_6225_1_3 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6225_1_222 e) (ec99905_6225_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_6225_1_222 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_6225_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6225_1_222 e) (ec99905_6225_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_6225_1_222 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_6225_1_3 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6225_1_222 e) (ec99905_6225_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_6225_1_222 e) → @LE.le Real Real.instLE (ec99905_6225_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6225_1_222 e) (ec99905_6225_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_6225_1_222 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_6225_1_3 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6225_1_222 e) (ec99905_6225_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_6225_1_222 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_6225_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6225_1_222 e) (ec99905_6225_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_6225_1_222 e) → @LE.le Real Real.instLE (ec99905_6225_1_222 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6225_1_222 e) (ec99905_6225_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_6225_1_3 e) → @LE.le Real Real.instLE (ec99905_6225_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6225_1_222 e) (ec99905_6225_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6225_1_222 e) (ec99905_6225_1_3 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6225_1_222 e) (ec99905_6225_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_222 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_3 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6225_1_222 e) (ec99905_6225_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6225_1_222 e) (ec99905_6225_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_222 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_3 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_6225_1_222 e) (ec99905_6225_1_3 e)

private theorem ec99905_6225_1_269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468) ec99905_6225_1_30 (ec99905_6225_1_229 e) ec99905_6225_1_30 (ec99905_6225_1_229 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 73786976294838206468) ec99905_6225_1_30 (ec99905_6225_1_229 e)

private theorem ec99905_6225_1_271 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_6225_1_192) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec99905_6225_1_54)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_6225_1_192 ec99905_6225_1_54 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))

private theorem ec99905_6225_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468) ec99905_6225_1_30 (ec99905_6225_1_229 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206468) ec99905_6225_1_30 (ec99905_6225_1_229 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_30 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 73786976294838206468) ec99905_6225_1_30 (ec99905_6225_1_229 e)

private theorem ec99905_6225_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468) ec99905_6225_1_30 (ec99905_6225_1_229 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206468) ec99905_6225_1_30 (ec99905_6225_1_229 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_30 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 73786976294838206468) ec99905_6225_1_30 (ec99905_6225_1_229 e)

private theorem ec99905_6225_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_276 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_276 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_276 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_6225_1_276 e)

private theorem ec99905_6225_1_289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_6225_1_284 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_6225_1_284 e))) (ec99905_6225_1_284 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_6225_1_284 e)

private theorem ec99905_6225_1_293 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_6225_1_284 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_6225_1_289 e).1

private theorem ec99905_6225_1_320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec99905_6225_1_284 e)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec99905_6225_1_284 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_6225_1_284 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_39 (nat_lit 1) (ec99905_6225_1_284 e)

private theorem ec99905_6225_1_326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_226 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_226 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_6225_1_226 e)).2.1 (ec99905_6225_1_160 e)

private theorem ec99905_6225_1_337 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2644) ec99905_6225_1_41 ec99905_6225_1_301 ec99905_6225_1_41 ec99905_6225_1_301 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 2644) ec99905_6225_1_41 ec99905_6225_1_301

private theorem ec99905_6225_1_338 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec99905_6225_1_36 ec99905_6225_1_298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_6225_1_36 ec99905_6225_1_298) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_36 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 404) ec99905_6225_1_36 ec99905_6225_1_298

private theorem ec99905_6225_1_339 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec99905_6225_1_36 ec99905_6225_1_298 ec99905_6225_1_36 ec99905_6225_1_298 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 404) ec99905_6225_1_36 ec99905_6225_1_298

private theorem ec99905_6225_1_341 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec99905_6225_1_36 ec99905_6225_1_298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_6225_1_36 ec99905_6225_1_298) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_36 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 404) ec99905_6225_1_36 ec99905_6225_1_298

private theorem ec99905_6225_1_343 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2644) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2644) ec99905_6225_1_41 ec99905_6225_1_301 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2644) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2644) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2644) ec99905_6225_1_41 ec99905_6225_1_301) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_41 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 2644) ec99905_6225_1_41 ec99905_6225_1_301

private theorem ec99905_6225_1_344 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2644) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2644) ec99905_6225_1_41 ec99905_6225_1_301 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2644) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2644) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2644) ec99905_6225_1_41 ec99905_6225_1_301) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_41 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 2644) ec99905_6225_1_41 ec99905_6225_1_301

private theorem ec99905_6225_1_353 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec99905_6225_1_29 ec99905_6225_1_309 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec99905_6225_1_29 ec99905_6225_1_309) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_29 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 676) ec99905_6225_1_29 ec99905_6225_1_309

private theorem ec99905_6225_1_354 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_6225_1_40 ec99905_6225_1_310 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_6225_1_40 ec99905_6225_1_310) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_40 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec99905_6225_1_40 ec99905_6225_1_310

private theorem ec99905_6225_1_355 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_6225_1_40 ec99905_6225_1_310 ec99905_6225_1_40 ec99905_6225_1_310 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec99905_6225_1_40 ec99905_6225_1_310

private theorem ec99905_6225_1_358 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec99905_6225_1_29 ec99905_6225_1_309 ec99905_6225_1_29 ec99905_6225_1_309 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 676) ec99905_6225_1_29 ec99905_6225_1_309

private theorem ec99905_6225_1_359 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec99905_6225_1_29 ec99905_6225_1_309 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec99905_6225_1_29 ec99905_6225_1_309) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_29 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 676) ec99905_6225_1_29 ec99905_6225_1_309

private theorem ec99905_6225_1_360 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_6225_1_40 ec99905_6225_1_310 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_6225_1_40 ec99905_6225_1_310) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_40 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec99905_6225_1_40 ec99905_6225_1_310

private theorem ec99905_6225_1_364 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_6225_1_356 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_6225_1_356 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_6225_1_356

private theorem ec99905_6225_1_367 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_6225_1_356 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_6225_1_356 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec99905_6225_1_356

private theorem ec99905_6225_1_385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_186 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_205 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_6225_1_186 e) (ec99905_6225_1_205 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec99905_6225_1_27 (ec99905_6225_1_6 e))

private theorem ec99905_6225_1_392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_6225_1_199) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_57 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_6225_1_199 (ec99905_6225_1_57 e) (ec99905_6225_1_23 e ec_h0) ec99905_6225_1_200

private theorem ec99905_6225_1_393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_6225_1_57 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_199 (ec99905_6225_1_57 e) ec99905_6225_1_200 (ec99905_6225_1_23 e ec_h0)

private theorem ec99905_6225_1_413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_227 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_55 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_6225_1_227 e) (ec99905_6225_1_55 e) (ec99905_6225_1_25 e ec_h0) (ec99905_6225_1_234 e)

private theorem ec99905_6225_1_414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_6225_1_69 (ec99905_6225_1_394 e) ec99905_6225_1_69 (ec99905_6225_1_394 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec99905_6225_1_69 (ec99905_6225_1_394 e)

private theorem ec99905_6225_1_415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_6225_1_69 (ec99905_6225_1_394 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_6225_1_69 (ec99905_6225_1_394 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_69 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec99905_6225_1_69 (ec99905_6225_1_394 e)

private theorem ec99905_6225_1_418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_6225_1_69 (ec99905_6225_1_394 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_6225_1_69 (ec99905_6225_1_394 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_69 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec99905_6225_1_69 (ec99905_6225_1_394 e)

private theorem ec99905_6225_1_419 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_6225_1_69 (ec99905_6225_1_394 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_6225_1_69 (ec99905_6225_1_394 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec99905_6225_1_69 (ec99905_6225_1_394 e)

private theorem ec99905_6225_1_422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_417 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_6225_1_417 e)

private theorem ec99905_6225_1_423 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_417 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_417 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_417 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_6225_1_417 e)

private theorem ec99905_6225_1_424 :
    @LE.le Real Real.instLE ec99905_6225_1_192 ec99905_6225_1_211 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_6225_1_211 ec99905_6225_1_192 ec99905_6225_1_198.2

private theorem ec99905_6225_1_428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_6225_1_64 (ec99905_6225_1_404 e) ec99905_6225_1_64 (ec99905_6225_1_404 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 404004) ec99905_6225_1_64 (ec99905_6225_1_404 e)

private theorem ec99905_6225_1_431 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_6225_1_64 (ec99905_6225_1_404 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_6225_1_64 (ec99905_6225_1_404 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_64 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 404004) ec99905_6225_1_64 (ec99905_6225_1_404 e)

private theorem ec99905_6225_1_433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_6225_1_64 (ec99905_6225_1_404 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_6225_1_64 (ec99905_6225_1_404 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 404004) ec99905_6225_1_64 (ec99905_6225_1_404 e)

private theorem ec99905_6225_1_434 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_6225_1_64 (ec99905_6225_1_404 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_6225_1_64 (ec99905_6225_1_404 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_64 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 404004) ec99905_6225_1_64 (ec99905_6225_1_404 e)

private theorem ec99905_6225_1_435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_432 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_432 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_6225_1_432 e)

private theorem ec99905_6225_1_446 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_6225_1_226 e) (ec99905_6225_1_249 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec99905_6225_1_249 e) (ec99905_6225_1_226 e) (ec99905_6225_1_233 e)

private theorem ec99905_6225_1_461 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468) ec99905_6225_1_30 (ec99905_6225_1_229 e) ec99905_6225_1_17 ec99905_6225_1_127 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 73786976294838206468) ec99905_6225_1_30 (ec99905_6225_1_229 e) ec99905_6225_1_17 (ec99905_6225_1_75 e) ec99905_6225_1_127 (ec99905_6225_1_269 e)

private theorem ec99905_6225_1_468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_6225_1_114 (ec99905_6225_1_463 e) ec99905_6225_1_114 (ec99905_6225_1_463 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4002640) ec99905_6225_1_114 (ec99905_6225_1_463 e)

private theorem ec99905_6225_1_469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_6225_1_114 (ec99905_6225_1_463 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_6225_1_114 (ec99905_6225_1_463 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4002640) ec99905_6225_1_114 (ec99905_6225_1_463 e)

private theorem ec99905_6225_1_472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_6225_1_114 (ec99905_6225_1_463 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_6225_1_114 (ec99905_6225_1_463 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_114 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4002640) ec99905_6225_1_114 (ec99905_6225_1_463 e)

private theorem ec99905_6225_1_474 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_6225_1_114 (ec99905_6225_1_463 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_6225_1_114 (ec99905_6225_1_463 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_114 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4002640) ec99905_6225_1_114 (ec99905_6225_1_463 e)

private theorem ec99905_6225_1_475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_470 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_470 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_470 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_6225_1_470 e)

private theorem ec99905_6225_1_476 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_470 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_470 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_6225_1_470 e)

private theorem ec99905_6225_1_477 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_470 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_470 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_6225_1_470 e)

private theorem ec99905_6225_1_478 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_470 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_470 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_6225_1_470 e)

private theorem ec99905_6225_1_479 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_470 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_470 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_470 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_6225_1_470 e)

private theorem ec99905_6225_1_480 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_470 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_470 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_470 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_6225_1_470 e)

private theorem ec99905_6225_1_499 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_205 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_57 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_6225_1_205 e) (ec99905_6225_1_57 e) Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_6225_1_81 (ec99905_6225_1_57 e) Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_6225_1_27)) ((by decide +kernel))).1 (ec99905_6225_1_393 e ec_h0)

private theorem ec99905_6225_1_503 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec99905_6225_1_36 ec99905_6225_1_298 ec99905_6225_1_7 ec99905_6225_1_129 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 404) ec99905_6225_1_36 ec99905_6225_1_298 ec99905_6225_1_7 ec99905_6225_1_192 ec99905_6225_1_129 ec99905_6225_1_339

private theorem ec99905_6225_1_504 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2644) ec99905_6225_1_41 ec99905_6225_1_301 ec99905_6225_1_14 ec99905_6225_1_246 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 2644) ec99905_6225_1_41 ec99905_6225_1_301 ec99905_6225_1_14 ec99905_6225_1_26 ec99905_6225_1_246 ec99905_6225_1_337

private theorem ec99905_6225_1_509 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6225_1_222 e) (ec99905_6225_1_3 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_6225_1_259 e).1 ((ec99905_6225_1_174 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_6225_1_227 e) (ec99905_6225_1_55 e) (ec99905_6225_1_234 e) (ec99905_6225_1_25 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_54 (ec99905_6225_1_3 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec99905_6225_1_24 e ec_h0))

private theorem ec99905_6225_1_511 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_6225_1_40 ec99905_6225_1_310 ec99905_6225_1_20 ec99905_6225_1_139 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec99905_6225_1_40 ec99905_6225_1_310 ec99905_6225_1_20 ec99905_6225_1_203 ec99905_6225_1_139 ec99905_6225_1_355

private theorem ec99905_6225_1_512 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec99905_6225_1_29 ec99905_6225_1_309 ec99905_6225_1_4 ec99905_6225_1_132 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 676) ec99905_6225_1_29 ec99905_6225_1_309 ec99905_6225_1_4 ec99905_6225_1_203 ec99905_6225_1_132 ec99905_6225_1_358

private theorem ec99905_6225_1_514 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206468) ec99905_6225_1_30 (ec99905_6225_1_229 e)) ec99905_6225_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_30 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_273 e (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206468)) (ec99905_6225_1_461 e)

private theorem ec99905_6225_1_528 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6225_1_222 e) (ec99905_6225_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_222 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_3 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_6225_1_259 e).2.2.2.2.2.2.2.2.2.2.1 (ec99905_6225_1_509 e ec_h0)

private theorem ec99905_6225_1_534 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_6225_1_69 (ec99905_6225_1_394 e) ec99905_6225_1_37 (ec99905_6225_1_307 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_419 e ec99905_6225_1_37 (ec99905_6225_1_88 e) (ec99905_6225_1_307 e) (ec99905_6225_1_414 e)

private theorem ec99905_6225_1_540 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_6225_1_64 (ec99905_6225_1_404 e) ec99905_6225_1_38 (ec99905_6225_1_333 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_433 e ec99905_6225_1_38 (ec99905_6225_1_88 e) (ec99905_6225_1_333 e) (ec99905_6225_1_428 e)

private theorem ec99905_6225_1_558 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_6225_1_69 (ec99905_6225_1_394 e) ec99905_6225_1_12 (ec99905_6225_1_257 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_419 e ec99905_6225_1_12 ec99905_6225_1_26 (ec99905_6225_1_257 e) (ec99905_6225_1_534 e)

private theorem ec99905_6225_1_559 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_6225_1_114 (ec99905_6225_1_463 e) ec99905_6225_1_65 ec99905_6225_1_391 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_469 e ec99905_6225_1_65 (ec99905_6225_1_242 e) ec99905_6225_1_391 (ec99905_6225_1_468 e)

private theorem ec99905_6225_1_562 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_6225_1_64 (ec99905_6225_1_404 e) ec99905_6225_1_9 ec99905_6225_1_120 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_433 e ec99905_6225_1_9 (ec99905_6225_1_242 e) ec99905_6225_1_120 (ec99905_6225_1_540 e)

private theorem ec99905_6225_1_564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1)

private theorem ec99905_6225_1_565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_162 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1)

private theorem ec99905_6225_1_566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_162 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1)

private theorem ec99905_6225_1_567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1)

private theorem ec99905_6225_1_568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_563 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_563 e X ec_h1) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_563 e X ec_h1) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_6225_1_563 e X ec_h1)

private theorem ec99905_6225_1_569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_563 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_563 e X ec_h1) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_563 e X ec_h1) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_6225_1_563 e X ec_h1)

private theorem ec99905_6225_1_570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_563 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_563 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_6225_1_563 e X ec_h1)

private theorem ec99905_6225_1_571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_563 e X ec_h1) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_563 e X ec_h1) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_563 e X ec_h1) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_6225_1_563 e X ec_h1)

private theorem ec99905_6225_1_572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_563 e X ec_h1) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_563 e X ec_h1) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_6225_1_563 e X ec_h1)

private theorem ec99905_6225_1_584 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032563224238113956823040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032563224238113956823040) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e)

private theorem ec99905_6225_1_585 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032563224238113956823040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032563224238113956823040) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_241 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e)

private theorem ec99905_6225_1_586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e) ec99905_6225_1_241 (ec99905_6225_1_580 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e)

private theorem ec99905_6225_1_587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032563224238113956823040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032563224238113956823040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032563224238113956823040) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_241 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e)

private theorem ec99905_6225_1_588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_583 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_583 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_6225_1_583 e)

private theorem ec99905_6225_1_589 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_6225_1_583 e)

private theorem ec99905_6225_1_590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_6225_1_583 e)

private theorem ec99905_6225_1_591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_583 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_6225_1_583 e)

private theorem ec99905_6225_1_592 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_583 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_583 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_6225_1_583 e)

private theorem ec99905_6225_1_593 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_583 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_583 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_6225_1_583 e)

private theorem ec99905_6225_1_594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_583 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_583 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_6225_1_583 e)

private theorem ec99905_6225_1_595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_583 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_583 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_583 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_6225_1_583 e)

private theorem ec99905_6225_1_596 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_583 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_583 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_6225_1_583 e)

private theorem ec99905_6225_1_598 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_6225_1_114 (ec99905_6225_1_463 e) ec99905_6225_1_28 ec99905_6225_1_230 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_469 e ec99905_6225_1_28 ec99905_6225_1_203 ec99905_6225_1_230 (ec99905_6225_1_559 e)

private theorem ec99905_6225_1_600 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_583 e) ec99905_6225_1_54 ec99905_6225_1_254 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_583 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_6225_1_54) (Nat.mul n ec99905_6225_1_254) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_594 e ec99905_6225_1_54 ec99905_6225_1_254

private theorem ec99905_6225_1_604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_6225_1_114 (ec99905_6225_1_463 e) ec99905_6225_1_21 ec99905_6225_1_133 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_469 e ec99905_6225_1_21 ec99905_6225_1_76 ec99905_6225_1_133 (ec99905_6225_1_598 e)

private theorem ec99905_6225_1_608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_294 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)

private theorem ec99905_6225_1_609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)

private theorem ec99905_6225_1_610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)

private theorem ec99905_6225_1_611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48356958923821895866628415680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48356958923821895866628415680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48356958923821895866628415680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_294 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)

private theorem ec99905_6225_1_612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_6225_1_607 e X ec_h1)

private theorem ec99905_6225_1_613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_6225_1_607 e X ec_h1)

private theorem ec99905_6225_1_614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_6225_1_607 e X ec_h1)

private theorem ec99905_6225_1_615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_6225_1_607 e X ec_h1)

private theorem ec99905_6225_1_616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_6225_1_607 e X ec_h1)

private theorem ec99905_6225_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_6225_1_607 e X ec_h1)

private theorem ec99905_6225_1_618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_6225_1_607 e X ec_h1)

private theorem ec99905_6225_1_619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_6225_1_607 e X ec_h1)

private theorem ec99905_6225_1_620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_6225_1_607 e X ec_h1)

private theorem ec99905_6225_1_621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_6225_1_607 e X ec_h1)

private theorem ec99905_6225_1_622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_6225_1_114 (ec99905_6225_1_463 e)) ec99905_6225_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_114 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_472 e (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_6225_1_604 e)

private theorem ec99905_6225_1_624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_54 ec99905_6225_1_305 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_6225_1_54) (Nat.mul n ec99905_6225_1_305) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_620 e X ec_h1 ec99905_6225_1_54 ec99905_6225_1_305

private theorem ec99905_6225_1_625 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_203 ec99905_6225_1_368 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_6225_1_203) (Nat.mul n ec99905_6225_1_368) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_620 e X ec_h1 ec99905_6225_1_203 ec99905_6225_1_368

private theorem ec99905_6225_1_628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1) ec99905_6225_1_153 (ec99905_6225_1_552 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_567 e X ec_h1 ec99905_6225_1_153 (ec99905_6225_1_224 e) (ec99905_6225_1_552 e X ec_h1) (ec99905_6225_1_564 e X ec_h1)

private theorem ec99905_6225_1_629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e) ec99905_6225_1_214 (ec99905_6225_1_576 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_584 e ec99905_6225_1_214 (ec99905_6225_1_249 e) (ec99905_6225_1_576 e) (ec99905_6225_1_586 e)

private theorem ec99905_6225_1_631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1) ec99905_6225_1_121 (ec99905_6225_1_546 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_567 e X ec_h1 ec99905_6225_1_121 (ec99905_6225_1_215 e X ec_h1) (ec99905_6225_1_546 e X ec_h1) (ec99905_6225_1_628 e X ec_h1)

private theorem ec99905_6225_1_632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) ec99905_6225_1_286 (ec99905_6225_1_605 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_609 e X ec_h1 ec99905_6225_1_286 (ec99905_6225_1_42 e) (ec99905_6225_1_605 e X ec_h1) (ec99905_6225_1_610 e X ec_h1)

private theorem ec99905_6225_1_633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1) ec99905_6225_1_93 (ec99905_6225_1_533 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_567 e X ec_h1 ec99905_6225_1_93 (ec99905_6225_1_245 e) (ec99905_6225_1_533 e X ec_h1) (ec99905_6225_1_631 e X ec_h1)

private theorem ec99905_6225_1_634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e) ec99905_6225_1_207 (ec99905_6225_1_574 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_584 e ec99905_6225_1_207 (ec99905_6225_1_42 e) (ec99905_6225_1_574 e) (ec99905_6225_1_629 e)

private theorem ec99905_6225_1_635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1) ec99905_6225_1_58 (ec99905_6225_1_492 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_567 e X ec_h1 ec99905_6225_1_58 (ec99905_6225_1_399 e X ec_h1) (ec99905_6225_1_492 e X ec_h1) (ec99905_6225_1_633 e X ec_h1)

private theorem ec99905_6225_1_636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e) ec99905_6225_1_189 (ec99905_6225_1_557 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_584 e ec99905_6225_1_189 (ec99905_6225_1_237 e) (ec99905_6225_1_557 e) (ec99905_6225_1_634 e)

private theorem ec99905_6225_1_637 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1) ec99905_6225_1_31 (ec99905_6225_1_436 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_567 e X ec_h1 ec99905_6225_1_31 (ec99905_6225_1_284 e) (ec99905_6225_1_436 e X ec_h1) (ec99905_6225_1_635 e X ec_h1)

private theorem ec99905_6225_1_638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1)) (ec99905_6225_1_284 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_162 ec99905_6225_1_31) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_566 e X ec_h1 ec99905_6225_1_31 (ec99905_6225_1_284 e) (ec99905_6225_1_436 e X ec_h1) (ec99905_6225_1_635 e X ec_h1)

private theorem ec99905_6225_1_639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) ec99905_6225_1_277 (ec99905_6225_1_603 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_609 e X ec_h1 ec99905_6225_1_277 (ec99905_6225_1_237 e) (ec99905_6225_1_603 e X ec_h1) (ec99905_6225_1_632 e X ec_h1)

private theorem ec99905_6225_1_640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1) ec99905_6225_1_11 (ec99905_6225_1_248 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_567 e X ec_h1 ec99905_6225_1_11 (ec99905_6225_1_304 e) (ec99905_6225_1_248 e X ec_h1) (ec99905_6225_1_637 e X ec_h1)

private theorem ec99905_6225_1_641 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e) ec99905_6225_1_177 (ec99905_6225_1_544 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_584 e ec99905_6225_1_177 (ec99905_6225_1_295 e) (ec99905_6225_1_544 e) (ec99905_6225_1_636 e)

private theorem ec99905_6225_1_642 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e) ec99905_6225_1_164 (ec99905_6225_1_539 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_584 e ec99905_6225_1_164 (ec99905_6225_1_88 e) (ec99905_6225_1_539 e) (ec99905_6225_1_641 e)

private theorem ec99905_6225_1_643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) ec99905_6225_1_264 (ec99905_6225_1_599 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_609 e X ec_h1 ec99905_6225_1_264 (ec99905_6225_1_295 e) (ec99905_6225_1_599 e X ec_h1) (ec99905_6225_1_639 e X ec_h1)

private theorem ec99905_6225_1_644 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e) ec99905_6225_1_156 (ec99905_6225_1_524 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_584 e ec99905_6225_1_156 (ec99905_6225_1_242 e) (ec99905_6225_1_524 e) (ec99905_6225_1_642 e)

private theorem ec99905_6225_1_645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e) ec99905_6225_1_126 (ec99905_6225_1_494 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_584 e ec99905_6225_1_126 ec99905_6225_1_203 (ec99905_6225_1_494 e) (ec99905_6225_1_644 e)

private theorem ec99905_6225_1_646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) ec99905_6225_1_256 (ec99905_6225_1_581 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_609 e X ec_h1 ec99905_6225_1_256 (ec99905_6225_1_88 e) (ec99905_6225_1_581 e X ec_h1) (ec99905_6225_1_643 e X ec_h1)

private theorem ec99905_6225_1_647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e) ec99905_6225_1_96 (ec99905_6225_1_443 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_584 e ec99905_6225_1_96 (ec99905_6225_1_243 e) (ec99905_6225_1_443 e) (ec99905_6225_1_645 e)

private theorem ec99905_6225_1_648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e) ec99905_6225_1_67 (ec99905_6225_1_400 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_584 e ec99905_6225_1_67 ec99905_6225_1_76 (ec99905_6225_1_400 e) (ec99905_6225_1_647 e)

private theorem ec99905_6225_1_649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) ec99905_6225_1_235 (ec99905_6225_1_577 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_609 e X ec_h1 ec99905_6225_1_235 (ec99905_6225_1_242 e) (ec99905_6225_1_577 e X ec_h1) (ec99905_6225_1_646 e X ec_h1)

private theorem ec99905_6225_1_650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e) ec99905_6225_1_33 (ec99905_6225_1_324 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_584 e ec99905_6225_1_33 (ec99905_6225_1_75 e) (ec99905_6225_1_324 e) (ec99905_6225_1_648 e)

private theorem ec99905_6225_1_651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e)) (ec99905_6225_1_226 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_241 ec99905_6225_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_585 e ec99905_6225_1_18 (ec99905_6225_1_226 e) ec99905_6225_1_122 (ec99905_6225_1_650 e)

private theorem ec99905_6225_1_652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e) ec99905_6225_1_18 ec99905_6225_1_122 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_584 e ec99905_6225_1_18 (ec99905_6225_1_226 e) ec99905_6225_1_122 (ec99905_6225_1_650 e)

private theorem ec99905_6225_1_653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (ec99905_6225_1_226 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_294 ec99905_6225_1_212) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_611 e X ec_h1 ec99905_6225_1_212 (ec99905_6225_1_226 e) (ec99905_6225_1_573 e X ec_h1) (ec99905_6225_1_649 e X ec_h1)

private theorem ec99905_6225_1_654 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) ec99905_6225_1_212 (ec99905_6225_1_573 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_609 e X ec_h1 ec99905_6225_1_212 (ec99905_6225_1_226 e) (ec99905_6225_1_573 e X ec_h1) (ec99905_6225_1_649 e X ec_h1)

private theorem ec99905_6225_1_655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e)) ec99905_6225_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_241 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_585 e (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032563224238113956823040)) (ec99905_6225_1_652 e)

private theorem ec99905_6225_1_656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) ec99905_6225_1_209 (ec99905_6225_1_556 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_609 e X ec_h1 ec99905_6225_1_209 (ec99905_6225_1_249 e) (ec99905_6225_1_556 e X ec_h1) (ec99905_6225_1_654 e X ec_h1)

private theorem ec99905_6225_1_657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) ec99905_6225_1_196 (ec99905_6225_1_549 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_609 e X ec_h1 ec99905_6225_1_196 ec99905_6225_1_26 (ec99905_6225_1_549 e X ec_h1) (ec99905_6225_1_656 e X ec_h1)

private theorem ec99905_6225_1_658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.mul (Nat.succ (nat_lit 196607)) ec99905_6225_1_459) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_589 e ec99905_6225_1_459 Bool.false (nat_lit 196607) (ec99905_6225_1_592 e (ec99905_6225_1_116 e) (ec99905_6225_1_242 e) ec99905_6225_1_347 ec99905_6225_1_323 (ec99905_6225_1_593 e (ec99905_6225_1_88 e) ec99905_6225_1_328 (nat_lit 1000) (ec99905_6225_1_587 e ec99905_6225_1_164 (ec99905_6225_1_88 e) (ec99905_6225_1_539 e) (ec99905_6225_1_641 e))) (ec99905_6225_1_585 e ec99905_6225_1_156 (ec99905_6225_1_242 e) (ec99905_6225_1_524 e) (ec99905_6225_1_642 e)) (ec99905_6225_1_184 e))

private theorem ec99905_6225_1_659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_6225_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_294 ec99905_6225_1_179) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_608 e X ec_h1 ec99905_6225_1_179 (ec99905_6225_1_221 e) (ec99905_6225_1_542 e X ec_h1) (ec99905_6225_1_657 e X ec_h1)

private theorem ec99905_6225_1_660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) ec99905_6225_1_179 (ec99905_6225_1_542 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_609 e X ec_h1 ec99905_6225_1_179 (ec99905_6225_1_221 e) (ec99905_6225_1_542 e X ec_h1) (ec99905_6225_1_657 e X ec_h1)

private theorem ec99905_6225_1_661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (ec99905_6225_1_221 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_294 ec99905_6225_1_179) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_611 e X ec_h1 ec99905_6225_1_179 (ec99905_6225_1_221 e) (ec99905_6225_1_542 e X ec_h1) (ec99905_6225_1_657 e X ec_h1)

private theorem ec99905_6225_1_662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_6225_1_237 e) (ec99905_6225_1_118 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_285 ec99905_6225_1_366) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_592 e (ec99905_6225_1_118 e) (ec99905_6225_1_237 e) ec99905_6225_1_285 ec99905_6225_1_366 (ec99905_6225_1_593 e (ec99905_6225_1_75 e) ec99905_6225_1_274 (nat_lit 10) (ec99905_6225_1_587 e ec99905_6225_1_33 (ec99905_6225_1_75 e) (ec99905_6225_1_324 e) (ec99905_6225_1_648 e))) (ec99905_6225_1_585 e ec99905_6225_1_189 (ec99905_6225_1_237 e) (ec99905_6225_1_557 e) (ec99905_6225_1_634 e))

private theorem ec99905_6225_1_663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_285 ec99905_6225_1_366) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_662 e (ec99905_6225_1_183 e)

private theorem ec99905_6225_1_664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_6225_1_243 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_6225_1_88 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_296 ec99905_6225_1_350) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_6225_1_583 e) (ec99905_6225_1_243 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_6225_1_88 e)) ec99905_6225_1_296 ec99905_6225_1_350 (ec99905_6225_1_587 e ec99905_6225_1_96 (ec99905_6225_1_243 e) (ec99905_6225_1_443 e) (ec99905_6225_1_645 e)) (ec99905_6225_1_594 e (ec99905_6225_1_88 e) ec99905_6225_1_332 (nat_lit 3) (ec99905_6225_1_585 e ec99905_6225_1_164 (ec99905_6225_1_88 e) (ec99905_6225_1_539 e) (ec99905_6225_1_641 e)))

private theorem ec99905_6225_1_665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_296 ec99905_6225_1_350) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_664 e (ec99905_6225_1_90 e ec99905_6225_1_27 ((by decide +kernel))).2.2.1

private theorem ec99905_6225_1_666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_6225_1_203) ec99905_6225_1_371 → @LE.le Real Real.instLE ec99905_6225_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_6225_1_203) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_407 ec99905_6225_1_371) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_615 e X ec_h1 ec99905_6225_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_6225_1_203) ec99905_6225_1_407 ec99905_6225_1_371 (ec99905_6225_1_612 e X ec_h1 ec99905_6225_1_26 ec99905_6225_1_401 (nat_lit 256) (ec99905_6225_1_608 e X ec_h1 ec99905_6225_1_196 ec99905_6225_1_26 (ec99905_6225_1_549 e X ec_h1) (ec99905_6225_1_656 e X ec_h1)))

private theorem ec99905_6225_1_667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_6225_1_451) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_589 e ec99905_6225_1_451 Bool.false (nat_lit 65535999) (ec99905_6225_1_663 e)

private theorem ec99905_6225_1_668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) ec99905_6225_1_169 (ec99905_6225_1_526 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_609 e X ec_h1 ec99905_6225_1_169 (ec99905_6225_1_197 e) (ec99905_6225_1_526 e X ec_h1) (ec99905_6225_1_660 e X ec_h1)

private theorem ec99905_6225_1_669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (ec99905_6225_1_197 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_294 ec99905_6225_1_169) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_611 e X ec_h1 ec99905_6225_1_169 (ec99905_6225_1_197 e) (ec99905_6225_1_526 e X ec_h1) (ec99905_6225_1_660 e X ec_h1)

private theorem ec99905_6225_1_670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_6225_1_197 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_294 ec99905_6225_1_169) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_608 e X ec_h1 ec99905_6225_1_169 (ec99905_6225_1_197 e) (ec99905_6225_1_526 e X ec_h1) (ec99905_6225_1_660 e X ec_h1)

private theorem ec99905_6225_1_671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (ec99905_6225_1_150 e) ec99905_6225_1_505 → @Eq Real (ec99905_6225_1_221 e) (ec99905_6225_1_150 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_397 ec99905_6225_1_505) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_613 e X ec_h1 (ec99905_6225_1_221 e) (ec99905_6225_1_150 e) ec99905_6225_1_397 ec99905_6225_1_505 (ec99905_6225_1_659 e X ec_h1)

private theorem ec99905_6225_1_672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @Eq Real (ec99905_6225_1_295 e) (ec99905_6225_1_275 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_520 ec99905_6225_1_430) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_618 e X ec_h1 (ec99905_6225_1_275 e) (ec99905_6225_1_295 e) ec99905_6225_1_520 ec99905_6225_1_430 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_6225_1_607 e X ec_h1) (ec99905_6225_1_237 e) (ec99905_6225_1_42 e) ec99905_6225_1_438 ec99905_6225_1_439 (ec99905_6225_1_608 e X ec_h1 ec99905_6225_1_277 (ec99905_6225_1_237 e) (ec99905_6225_1_603 e X ec_h1) (ec99905_6225_1_632 e X ec_h1)) (ec99905_6225_1_608 e X ec_h1 ec99905_6225_1_286 (ec99905_6225_1_42 e) (ec99905_6225_1_605 e X ec_h1) (ec99905_6225_1_610 e X ec_h1))) (ec99905_6225_1_611 e X ec_h1 ec99905_6225_1_264 (ec99905_6225_1_295 e) (ec99905_6225_1_599 e X ec_h1) (ec99905_6225_1_639 e X ec_h1))

private theorem ec99905_6225_1_673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_520 ec99905_6225_1_430) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_672 e X ec_h1 (ec99905_6225_1_528 e ec_h0)

private theorem ec99905_6225_1_674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_6225_1_452) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_589 e ec99905_6225_1_452 Bool.false (nat_lit 65535999) (ec99905_6225_1_665 e)

private theorem ec99905_6225_1_675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_6225_1_281 (ec99905_6225_1_242 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4002640) ec99905_6225_1_114 (ec99905_6225_1_463 e) (Nat.add ec99905_6225_1_398 ec99905_6225_1_388) ec99905_6225_1_281 (ec99905_6225_1_242 e) (Nat.add ec99905_6225_1_149 ec99905_6225_1_180) (ec99905_6225_1_115 ec99905_6225_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_6225_1_470 e) ec99905_6225_1_76 ec99905_6225_1_219 ec99905_6225_1_149 ec99905_6225_1_180 (ec99905_6225_1_472 e ec99905_6225_1_21 ec99905_6225_1_76 ec99905_6225_1_133 (ec99905_6225_1_598 e)) (ec99905_6225_1_478 e ec99905_6225_1_203 ec99905_6225_1_166 (nat_lit 64) (ec99905_6225_1_472 e ec99905_6225_1_28 ec99905_6225_1_203 ec99905_6225_1_230 (ec99905_6225_1_559 e)))) (ec99905_6225_1_474 e ec99905_6225_1_65 (ec99905_6225_1_242 e) ec99905_6225_1_391 (ec99905_6225_1_468 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_6225_1_480 e ec99905_6225_1_398 ec99905_6225_1_388 Bool.true Bool.true (ec99905_6225_1_480 e ec99905_6225_1_185 ec99905_6225_1_290 Bool.false Bool.true (ec99905_6225_1_476 e ec99905_6225_1_165 Bool.false (nat_lit 9) (ec99905_6225_1_479 e ec99905_6225_1_76 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_148 (nat_lit 0) (ec99905_6225_1_474 e ec99905_6225_1_21 ec99905_6225_1_76 ec99905_6225_1_133 (ec99905_6225_1_598 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_6225_1_470 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec99905_6225_1_76 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec99905_6225_1_476 e ec99905_6225_1_278 Bool.true (nat_lit 63) (ec99905_6225_1_475 e ec99905_6225_1_220 ec99905_6225_1_86 ec99905_6225_1_176 ec99905_6225_1_152 (ec99905_6225_1_477 e ec99905_6225_1_203 ec99905_6225_1_163 (nat_lit 10) (ec99905_6225_1_474 e ec99905_6225_1_28 ec99905_6225_1_203 ec99905_6225_1_230 (ec99905_6225_1_559 e))) (ec99905_6225_1_478 e ec99905_6225_1_54 ec99905_6225_1_136 (nat_lit 7) (ec99905_6225_1_622 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec99905_6225_1_40 ec99905_6225_1_310 (Nat.add ec99905_6225_1_124 ec99905_6225_1_98) ec99905_6225_1_220 ec99905_6225_1_86 (Nat.mul (nat_lit 10) ec99905_6225_1_110) (Nat.mul (nat_lit 7) ec99905_6225_1_70) (ec99905_6225_1_367 ec99905_6225_1_203 ec99905_6225_1_110 (nat_lit 10) (ec99905_6225_1_354 ec99905_6225_1_20 ec99905_6225_1_203 ec99905_6225_1_139 ec99905_6225_1_355)) (ec99905_6225_1_364 ec99905_6225_1_54 ec99905_6225_1_70 (nat_lit 7) (ec99905_6225_1_360 (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_6225_1_511)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_6225_1_356 ec99905_6225_1_218 ec99905_6225_1_83 ec99905_6225_1_124 ec99905_6225_1_98 (ec99905_6225_1_364 ec99905_6225_1_203 ec99905_6225_1_106 (nat_lit 100) (ec99905_6225_1_360 ec99905_6225_1_20 ec99905_6225_1_203 ec99905_6225_1_139 ec99905_6225_1_355)) (ec99905_6225_1_367 ec99905_6225_1_54 ec99905_6225_1_68 (nat_lit 70) (ec99905_6225_1_354 (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_6225_1_511)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))))) (ec99905_6225_1_480 e ec99905_6225_1_291 ec99905_6225_1_172 Bool.false Bool.true (ec99905_6225_1_476 e ec99905_6225_1_270 Bool.false (nat_lit 9) (ec99905_6225_1_479 e ec99905_6225_1_82 (ec99905_6225_1_242 e) ec99905_6225_1_158 ec99905_6225_1_182 (ec99905_6225_1_477 e ec99905_6225_1_54 ec99905_6225_1_138 (nat_lit 100000) (ec99905_6225_1_474 e (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_6225_1_604 e))) (ec99905_6225_1_472 e ec99905_6225_1_65 (ec99905_6225_1_242 e) ec99905_6225_1_391 (ec99905_6225_1_468 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 404004) ec99905_6225_1_64 (ec99905_6225_1_404 e) (Nat.add ec99905_6225_1_258 ec99905_6225_1_250) ec99905_6225_1_82 (ec99905_6225_1_242 e) (Nat.mul (nat_lit 100000) ec99905_6225_1_113) (ec99905_6225_1_77 ec99905_6225_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_6225_1_432 e) ec99905_6225_1_54 ec99905_6225_1_113 (nat_lit 100000) (ec99905_6225_1_431 e (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_6225_1_562 e))) (ec99905_6225_1_434 e ec99905_6225_1_9 (ec99905_6225_1_242 e) ec99905_6225_1_120 (ec99905_6225_1_540 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_6225_1_432 e) ec99905_6225_1_258 ec99905_6225_1_250 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_6225_1_432 e) ec99905_6225_1_240 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_6225_1_432 e) ec99905_6225_1_80 (ec99905_6225_1_88 e) ec99905_6225_1_131 ec99905_6225_1_155 (ec99905_6225_1_435 e ec99905_6225_1_54 ec99905_6225_1_112 (nat_lit 100) (ec99905_6225_1_434 e (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_6225_1_562 e))) (ec99905_6225_1_431 e ec99905_6225_1_38 (ec99905_6225_1_88 e) (ec99905_6225_1_333 e) (ec99905_6225_1_428 e)) (ec99905_6225_1_100 ec99905_6225_1_211 (ec99905_6225_1_88 e) (ec99905_6225_1_100 ec99905_6225_1_192 ec99905_6225_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_6225_1_192 ec99905_6225_1_80 ec99905_6225_1_271) ec99905_6225_1_424) (ec99905_6225_1_392 e ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_6225_1_432 e) (ec99905_6225_1_116 e) (ec99905_6225_1_242 e) ec99905_6225_1_161 ec99905_6225_1_137 (ec99905_6225_1_435 e (ec99905_6225_1_88 e) ec99905_6225_1_159 (nat_lit 1000) (ec99905_6225_1_434 e ec99905_6225_1_38 (ec99905_6225_1_88 e) (ec99905_6225_1_333 e) (ec99905_6225_1_428 e))) (ec99905_6225_1_431 e ec99905_6225_1_9 (ec99905_6225_1_242 e) ec99905_6225_1_120 (ec99905_6225_1_540 e)) (ec99905_6225_1_184 e)))))) (ec99905_6225_1_476 e ec99905_6225_1_154 Bool.true (nat_lit 999551) (ec99905_6225_1_475 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_54 (nat_lit 0) ec99905_6225_1_136 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_6225_1_470 e)) (ec99905_6225_1_622 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec99905_6225_1_676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_6225_1_226 e) ec99905_6225_1_87 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_6225_1_226 e) ec99905_6225_1_87) (ec99905_6225_1_242 e) ec99905_6225_1_281 (ec99905_6225_1_39 (nat_lit 64) (ec99905_6225_1_226 e) ec99905_6225_1_54 ((ec99905_6225_1_175 e).1 (ec99905_6225_1_393 e ec_h0))) (ec99905_6225_1_675 e ec_h0)

private theorem ec99905_6225_1_677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_6225_1_87 (ec99905_6225_1_226 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_6225_1_226 e) ec99905_6225_1_87 (ec99905_6225_1_676 e ec_h0)

private theorem ec99905_6225_1_678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec99905_6225_1_226 e) (ec99905_6225_1_249 e) → @LT.lt Real Real.instLT ec99905_6225_1_87 (ec99905_6225_1_249 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_6225_1_103 (ec99905_6225_1_226 e) (ec99905_6225_1_249 e) (ec99905_6225_1_677 e ec_h0)

private theorem ec99905_6225_1_679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) ec99905_6225_1_530 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_457 ec99905_6225_1_530) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_590 e ec99905_6225_1_457 ec99905_6225_1_530 Bool.false Bool.false (ec99905_6225_1_667 e)

private theorem ec99905_6225_1_680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_6225_1_87 (ec99905_6225_1_249 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_6225_1_678 e ec_h0 (ec99905_6225_1_446 e)

private theorem ec99905_6225_1_681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec99905_6225_1_249 e) (ec99905_6225_1_75 e) → @LT.lt Real Real.instLT ec99905_6225_1_87 (ec99905_6225_1_75 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_6225_1_103 (ec99905_6225_1_249 e) (ec99905_6225_1_75 e) (ec99905_6225_1_680 e ec_h0)

private theorem ec99905_6225_1_682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_6225_1_87 (ec99905_6225_1_75 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_6225_1_681 e ec_h0 (ec99905_6225_1_413 e ec_h0)

private theorem ec99905_6225_1_683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_6225_1_117 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_294 ec99905_6225_1_147) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_608 e X ec_h1 ec99905_6225_1_147 (ec99905_6225_1_117 e) (ec99905_6225_1_513 e X ec_h1) (ec99905_6225_1_668 e X ec_h1)

private theorem ec99905_6225_1_684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (ec99905_6225_1_117 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_294 ec99905_6225_1_147) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_611 e X ec_h1 ec99905_6225_1_147 (ec99905_6225_1_117 e) (ec99905_6225_1_513 e X ec_h1) (ec99905_6225_1_668 e X ec_h1)

private theorem ec99905_6225_1_685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) ec99905_6225_1_147 (ec99905_6225_1_513 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_609 e X ec_h1 ec99905_6225_1_147 (ec99905_6225_1_117 e) (ec99905_6225_1_513 e X ec_h1) (ec99905_6225_1_668 e X ec_h1)

private theorem ec99905_6225_1_686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (ec99905_6225_1_221 e) ec99905_6225_1_395 → @Eq Real (ec99905_6225_1_197 e) (ec99905_6225_1_221 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_386 ec99905_6225_1_395) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_613 e X ec_h1 (ec99905_6225_1_197 e) (ec99905_6225_1_221 e) ec99905_6225_1_386 ec99905_6225_1_395 (ec99905_6225_1_670 e X ec_h1)

private theorem ec99905_6225_1_687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) ec99905_6225_1_460 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_456 ec99905_6225_1_460) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_590 e ec99905_6225_1_456 ec99905_6225_1_460 Bool.false Bool.false (ec99905_6225_1_674 e)

private theorem ec99905_6225_1_688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_583 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_243 e) ec99905_6225_1_223) (Nat.add ec99905_6225_1_300 ec99905_6225_1_319) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_595 e (ec99905_6225_1_243 e) ec99905_6225_1_223 ec99905_6225_1_300 ec99905_6225_1_319 (ec99905_6225_1_585 e ec99905_6225_1_96 (ec99905_6225_1_243 e) (ec99905_6225_1_443 e) (ec99905_6225_1_645 e)) (ec99905_6225_1_594 e ec99905_6225_1_203 ec99905_6225_1_306 (nat_lit 1) (ec99905_6225_1_585 e ec99905_6225_1_126 ec99905_6225_1_203 (ec99905_6225_1_494 e) (ec99905_6225_1_644 e)))

private theorem ec99905_6225_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_276 e) (Nat.add ec99905_6225_1_94 ec99905_6225_1_105) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_6225_1_283 e ec99905_6225_1_87 (ec99905_6225_1_75 e) ec99905_6225_1_94 ec99905_6225_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_6225_1_276 e) ec99905_6225_1_54 ec99905_6225_1_59 (nat_lit 18446744073709551616) (ec99905_6225_1_272 e (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206468)) (ec99905_6225_1_461 e))) (ec99905_6225_1_273 e ec99905_6225_1_17 (ec99905_6225_1_75 e) ec99905_6225_1_127 (ec99905_6225_1_269 e)) (ec99905_6225_1_682 e ec_h0)

private theorem ec99905_6225_1_690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_6225_1_543) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_621 e X ec_h1 ec99905_6225_1_543 Bool.false (nat_lit 65535999) (ec99905_6225_1_673 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_276 e) ec99905_6225_1_141 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_276 e) (Nat.add ec99905_6225_1_190 ec99905_6225_1_141) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_6225_1_276 e) ec99905_6225_1_190 ec99905_6225_1_141 Bool.true Bool.true (ec99905_6225_1_689 e ec_h0)

private theorem ec99905_6225_1_692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_276 e) (Nat.add ec99905_6225_1_190 ec99905_6225_1_141) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_6225_1_691 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_6225_1_276 e) ec99905_6225_1_111 Bool.true (nat_lit 18446744073709551614) (ec99905_6225_1_283 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_54 (nat_lit 0) ec99905_6225_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_6225_1_276 e)) (ec99905_6225_1_514 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))

private theorem ec99905_6225_1_693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_6225_1_117 e))) (Nat.mul (nat_lit 65536) ec99905_6225_1_380) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_612 e X ec_h1 (ec99905_6225_1_117 e) ec99905_6225_1_380 (nat_lit 65536) (ec99905_6225_1_683 e X ec_h1)

private theorem ec99905_6225_1_694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) ec99905_6225_1_130 (ec99905_6225_1_488 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_609 e X ec_h1 ec99905_6225_1_130 (ec99905_6225_1_85 X ec_h1) (ec99905_6225_1_488 e X ec_h1) (ec99905_6225_1_685 e X ec_h1)

private theorem ec99905_6225_1_695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (ec99905_6225_1_85 X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_294 ec99905_6225_1_130) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_611 e X ec_h1 ec99905_6225_1_130 (ec99905_6225_1_85 X ec_h1) (ec99905_6225_1_488 e X ec_h1) (ec99905_6225_1_685 e X ec_h1)

private theorem ec99905_6225_1_696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_6225_1_85 X ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_294 ec99905_6225_1_130) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_608 e X ec_h1 ec99905_6225_1_130 (ec99905_6225_1_85 X ec_h1) (ec99905_6225_1_488 e X ec_h1) (ec99905_6225_1_685 e X ec_h1)

private theorem ec99905_6225_1_697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_6225_1_54 (ec99905_6225_1_75 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 73786976294838206468) ec99905_6225_1_30 (ec99905_6225_1_229 e) (Nat.add ec99905_6225_1_190 ec99905_6225_1_141) ec99905_6225_1_54 (ec99905_6225_1_75 e) ec99905_6225_1_71 (ec99905_6225_1_43 ec99905_6225_1_17) (ec99905_6225_1_514 e) (ec99905_6225_1_272 e ec99905_6225_1_17 (ec99905_6225_1_75 e) ec99905_6225_1_127 (ec99905_6225_1_269 e)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec99905_6225_1_692 e ec_h0)

private theorem ec99905_6225_1_698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_6225_1_44 X ec_h1) (ec99905_6225_1_75 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_44 X ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_6225_1_75 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules_s841 Bool.false (ec99905_6225_1_44 X ec_h1) (ec99905_6225_1_75 e)).1 (ec99905_6225_1_697 e ec_h0)

private theorem ec99905_6225_1_699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_75 e) ec99905_6225_1_84) ec99905_6225_1_449 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_6225_1_117 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_75 e) ec99905_6225_1_84) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_387 ec99905_6225_1_449) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_614 e X ec_h1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_6225_1_117 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_75 e) ec99905_6225_1_84) ec99905_6225_1_387 ec99905_6225_1_449 (ec99905_6225_1_693 e X ec_h1)

private theorem ec99905_6225_1_700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) ec99905_6225_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_294 ec99905_6225_1_108) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_611 e X ec_h1 ec99905_6225_1_108 ec99905_6225_1_203 (ec99905_6225_1_444 e X ec_h1) (ec99905_6225_1_694 e X ec_h1)

private theorem ec99905_6225_1_701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) ec99905_6225_1_108 (ec99905_6225_1_444 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_609 e X ec_h1 ec99905_6225_1_108 ec99905_6225_1_203 (ec99905_6225_1_444 e X ec_h1) (ec99905_6225_1_694 e X ec_h1)

private theorem ec99905_6225_1_702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_6225_1_203) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_294 ec99905_6225_1_108) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_608 e X ec_h1 ec99905_6225_1_108 ec99905_6225_1_203 (ec99905_6225_1_444 e X ec_h1) (ec99905_6225_1_694 e X ec_h1)

private theorem ec99905_6225_1_703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (ec99905_6225_1_117 e) ec99905_6225_1_384 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_85 X ec_h1) (ec99905_6225_1_117 e)) (Nat.add ec99905_6225_1_373 ec99905_6225_1_384) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_616 e X ec_h1 (ec99905_6225_1_85 X ec_h1) (ec99905_6225_1_117 e) ec99905_6225_1_373 ec99905_6225_1_384 (ec99905_6225_1_695 e X ec_h1)

private theorem ec99905_6225_1_704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @Eq Real (ec99905_6225_1_242 e) (ec99905_6225_1_116 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_429 ec99905_6225_1_420) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_618 e X ec_h1 (ec99905_6225_1_116 e) (ec99905_6225_1_242 e) ec99905_6225_1_429 ec99905_6225_1_420 (ec99905_6225_1_612 e X ec_h1 (ec99905_6225_1_88 e) ec99905_6225_1_427 (nat_lit 1000) (ec99905_6225_1_608 e X ec_h1 ec99905_6225_1_256 (ec99905_6225_1_88 e) (ec99905_6225_1_581 e X ec_h1) (ec99905_6225_1_643 e X ec_h1))) (ec99905_6225_1_611 e X ec_h1 ec99905_6225_1_235 (ec99905_6225_1_242 e) (ec99905_6225_1_577 e X ec_h1) (ec99905_6225_1_646 e X ec_h1))

private theorem ec99905_6225_1_705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (ec99905_6225_1_197 e) ec99905_6225_1_389 → @LE.le Real Real.instLE (ec99905_6225_1_85 X ec_h1) (ec99905_6225_1_197 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_372 ec99905_6225_1_389) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_615 e X ec_h1 (ec99905_6225_1_85 X ec_h1) (ec99905_6225_1_197 e) ec99905_6225_1_372 ec99905_6225_1_389 (ec99905_6225_1_696 e X ec_h1)

private theorem ec99905_6225_1_706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_429 ec99905_6225_1_420) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_704 e X ec_h1 (ec99905_6225_1_184 e)

private theorem ec99905_6225_1_707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_6225_1_203)) (Nat.mul (nat_lit 100) ec99905_6225_1_365) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_612 e X ec_h1 ec99905_6225_1_203 ec99905_6225_1_365 (nat_lit 100) (ec99905_6225_1_702 e X ec_h1)

private theorem ec99905_6225_1_708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_6225_1_203) (Nat.mul (nat_lit 406) ec99905_6225_1_368) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_625 e X ec_h1 (nat_lit 406) (ec99905_6225_1_700 e X ec_h1)

private theorem ec99905_6225_1_709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_6225_1_203) (Nat.mul (nat_lit 1) ec99905_6225_1_368) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_625 e X ec_h1 (nat_lit 1) (ec99905_6225_1_700 e X ec_h1)

private theorem ec99905_6225_1_710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) ec99905_6225_1_74 (ec99905_6225_1_314 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_609 e X ec_h1 ec99905_6225_1_74 (ec99905_6225_1_213 e X ec_h1) (ec99905_6225_1_314 e) (ec99905_6225_1_701 e X ec_h1)

private theorem ec99905_6225_1_711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (ec99905_6225_1_213 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_294 ec99905_6225_1_74) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_611 e X ec_h1 ec99905_6225_1_74 (ec99905_6225_1_213 e X ec_h1) (ec99905_6225_1_314 e) (ec99905_6225_1_701 e X ec_h1)

private theorem ec99905_6225_1_712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_6225_1_213 e X ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_294 ec99905_6225_1_74) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_608 e X ec_h1 ec99905_6225_1_74 (ec99905_6225_1_213 e X ec_h1) (ec99905_6225_1_314 e) (ec99905_6225_1_701 e X ec_h1)

private theorem ec99905_6225_1_713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.mul (Nat.succ (nat_lit 65535)) ec99905_6225_1_515) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_621 e X ec_h1 ec99905_6225_1_515 Bool.false (nat_lit 65535) (ec99905_6225_1_706 e X ec_h1)

private theorem ec99905_6225_1_714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_6225_1_218 ec99905_6225_1_83 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_318 ec99905_6225_1_261) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_596 e ec99905_6225_1_218 ec99905_6225_1_83 ec99905_6225_1_318 ec99905_6225_1_261 (ec99905_6225_1_593 e ec99905_6225_1_203 ec99905_6225_1_311 (nat_lit 100) (ec99905_6225_1_587 e ec99905_6225_1_126 ec99905_6225_1_203 (ec99905_6225_1_494 e) (ec99905_6225_1_644 e))) (ec99905_6225_1_600 e (nat_lit 70) (ec99905_6225_1_655 e))

private theorem ec99905_6225_1_715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_318 ec99905_6225_1_261) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_714 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec99905_6225_1_716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.mul (Nat.succ (nat_lit 655359)) ec99905_6225_1_441) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_589 e ec99905_6225_1_441 Bool.true (nat_lit 655359) (ec99905_6225_1_715 e)

private theorem ec99905_6225_1_717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) ec99905_6225_1_32 (ec99905_6225_1_231 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_609 e X ec_h1 ec99905_6225_1_32 ec99905_6225_1_76 (ec99905_6225_1_231 e) (ec99905_6225_1_710 e X ec_h1)

private theorem ec99905_6225_1_718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_6225_1_76) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_294 ec99905_6225_1_32) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_608 e X ec_h1 ec99905_6225_1_32 ec99905_6225_1_76 (ec99905_6225_1_231 e) (ec99905_6225_1_710 e X ec_h1)

private theorem ec99905_6225_1_719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) ec99905_6225_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_294 ec99905_6225_1_32) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_611 e X ec_h1 ec99905_6225_1_32 ec99905_6225_1_76 (ec99905_6225_1_231 e) (ec99905_6225_1_710 e X ec_h1)

private theorem ec99905_6225_1_720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_83 ec99905_6225_1_313 → @LT.lt Real Real.instLT ec99905_6225_1_218 ec99905_6225_1_83 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_375 ec99905_6225_1_313) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_614 e X ec_h1 ec99905_6225_1_218 ec99905_6225_1_83 ec99905_6225_1_375 ec99905_6225_1_313 (ec99905_6225_1_707 e X ec_h1)

private theorem ec99905_6225_1_721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_223 ec99905_6225_1_374 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_213 e X ec_h1) ec99905_6225_1_223) (Nat.add ec99905_6225_1_348 ec99905_6225_1_374) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_616 e X ec_h1 (ec99905_6225_1_213 e X ec_h1) ec99905_6225_1_223 ec99905_6225_1_348 ec99905_6225_1_374 (ec99905_6225_1_711 e X ec_h1)

private theorem ec99905_6225_1_722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_85 X ec_h1) (ec99905_6225_1_117 e)) ec99905_6225_1_473 → @LE.le Real Real.instLE (ec99905_6225_1_213 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_85 X ec_h1) (ec99905_6225_1_117 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_345 ec99905_6225_1_473) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_615 e X ec_h1 (ec99905_6225_1_213 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_85 X ec_h1) (ec99905_6225_1_117 e)) ec99905_6225_1_345 ec99905_6225_1_473 (ec99905_6225_1_712 e X ec_h1)

private theorem ec99905_6225_1_723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_500 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_516 ec99905_6225_1_500) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_619 e X ec_h1 ec99905_6225_1_516 ec99905_6225_1_500 Bool.false Bool.false (ec99905_6225_1_713 e X ec_h1)

private theorem ec99905_6225_1_724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) ec99905_6225_1_532 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_445 ec99905_6225_1_532) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_590 e ec99905_6225_1_445 ec99905_6225_1_532 Bool.true Bool.false (ec99905_6225_1_716 e)

private theorem ec99905_6225_1_725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_6225_1_75 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_294 ec99905_6225_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_608 e X ec_h1 ec99905_6225_1_2 (ec99905_6225_1_75 e) ec99905_6225_1_135 (ec99905_6225_1_717 e X ec_h1)

private theorem ec99905_6225_1_726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (ec99905_6225_1_75 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_294 ec99905_6225_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_611 e X ec_h1 ec99905_6225_1_2 (ec99905_6225_1_75 e) ec99905_6225_1_135 (ec99905_6225_1_717 e X ec_h1)

private theorem ec99905_6225_1_727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) ec99905_6225_1_2 ec99905_6225_1_135 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_609 e X ec_h1 ec99905_6225_1_2 (ec99905_6225_1_75 e) ec99905_6225_1_135 (ec99905_6225_1_717 e X ec_h1)

private theorem ec99905_6225_1_728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_88 e) ec99905_6225_1_26) (Nat.add ec99905_6225_1_425 ec99905_6225_1_402) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_616 e X ec_h1 (ec99905_6225_1_88 e) ec99905_6225_1_26 ec99905_6225_1_425 ec99905_6225_1_402 (ec99905_6225_1_611 e X ec_h1 ec99905_6225_1_256 (ec99905_6225_1_88 e) (ec99905_6225_1_581 e X ec_h1) (ec99905_6225_1_643 e X ec_h1)) (ec99905_6225_1_611 e X ec_h1 ec99905_6225_1_196 ec99905_6225_1_26 (ec99905_6225_1_549 e X ec_h1) (ec99905_6225_1_656 e X ec_h1))

private theorem ec99905_6225_1_729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (ec99905_6225_1_42 e) ec99905_6225_1_440 → @LE.le Real Real.instLE ec99905_6225_1_76 (ec99905_6225_1_42 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_334 ec99905_6225_1_440) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_615 e X ec_h1 ec99905_6225_1_76 (ec99905_6225_1_42 e) ec99905_6225_1_334 ec99905_6225_1_440 (ec99905_6225_1_718 e X ec_h1)

private theorem ec99905_6225_1_730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_583 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_226 e) ec99905_6225_1_84) (Nat.add ec99905_6225_1_260 ec99905_6225_1_265) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_595 e (ec99905_6225_1_226 e) ec99905_6225_1_84 ec99905_6225_1_260 ec99905_6225_1_265 (ec99905_6225_1_651 e) (ec99905_6225_1_600 e (nat_lit 1048576) (ec99905_6225_1_655 e))

private theorem ec99905_6225_1_731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_6225_1_87 (ec99905_6225_1_226 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_262 ec99905_6225_1_260) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_596 e ec99905_6225_1_87 (ec99905_6225_1_226 e) ec99905_6225_1_262 ec99905_6225_1_260 (ec99905_6225_1_593 e ec99905_6225_1_54 ec99905_6225_1_252 (nat_lit 18446744073709551616) (ec99905_6225_1_587 e (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032563224238113956823040)) (ec99905_6225_1_652 e))) (ec99905_6225_1_651 e)

private theorem ec99905_6225_1_732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_6225_1_295 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_243 e) ec99905_6225_1_223) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_351 ec99905_6225_1_447) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_588 e (ec99905_6225_1_295 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_243 e) ec99905_6225_1_223) ec99905_6225_1_351 ec99905_6225_1_447 (ec99905_6225_1_587 e ec99905_6225_1_177 (ec99905_6225_1_295 e) (ec99905_6225_1_544 e) (ec99905_6225_1_636 e)) (ec99905_6225_1_688 e)

private theorem ec99905_6225_1_733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) ec99905_6225_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_294 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_611 e X ec_h1 (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48356958923821895866628415680)) (ec99905_6225_1_727 e X ec_h1)

private theorem ec99905_6225_1_734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_6225_1_54) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_294 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_608 e X ec_h1 (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48356958923821895866628415680)) (ec99905_6225_1_727 e X ec_h1)

private theorem ec99905_6225_1_735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @Eq Real ec99905_6225_1_76 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add (nat_lit 0) ec99905_6225_1_330) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_618 e X ec_h1 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_76 (nat_lit 0) ec99905_6225_1_330 (ec99905_6225_1_617 e X ec_h1) (ec99905_6225_1_719 e X ec_h1)

private theorem ec99905_6225_1_736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add (nat_lit 0) ec99905_6225_1_330) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_735 e X ec_h1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec99905_6225_1_737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_6225_1_75 e))) (Nat.mul (nat_lit 10) ec99905_6225_1_325) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_612 e X ec_h1 (ec99905_6225_1_75 e) ec99905_6225_1_325 (nat_lit 10) (ec99905_6225_1_725 e X ec_h1)

private theorem ec99905_6225_1_738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_84 ec99905_6225_1_322 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_75 e) ec99905_6225_1_84) (Nat.add ec99905_6225_1_321 ec99905_6225_1_322) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_616 e X ec_h1 (ec99905_6225_1_75 e) ec99905_6225_1_84 ec99905_6225_1_321 ec99905_6225_1_322 (ec99905_6225_1_726 e X ec_h1)

private theorem ec99905_6225_1_739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @Eq Real (ec99905_6225_1_249 e) (ec99905_6225_1_226 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_409 ec99905_6225_1_406) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_618 e X ec_h1 (ec99905_6225_1_226 e) (ec99905_6225_1_249 e) ec99905_6225_1_409 ec99905_6225_1_406 (ec99905_6225_1_608 e X ec_h1 ec99905_6225_1_212 (ec99905_6225_1_226 e) (ec99905_6225_1_573 e X ec_h1) (ec99905_6225_1_649 e X ec_h1)) (ec99905_6225_1_611 e X ec_h1 ec99905_6225_1_209 (ec99905_6225_1_249 e) (ec99905_6225_1_556 e X ec_h1) (ec99905_6225_1_654 e X ec_h1))

private theorem ec99905_6225_1_740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_409 ec99905_6225_1_406) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_739 e X ec_h1 (ec99905_6225_1_233 e)

private theorem ec99905_6225_1_741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_6225_1_54) (Nat.mul (nat_lit 70) ec99905_6225_1_305) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_624 e X ec_h1 (nat_lit 70) (ec99905_6225_1_733 e X ec_h1)

private theorem ec99905_6225_1_742 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_6225_1_54) (Nat.mul (nat_lit 1048576) ec99905_6225_1_305) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_624 e X ec_h1 (nat_lit 1048576) (ec99905_6225_1_733 e X ec_h1)

private theorem ec99905_6225_1_743 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_6225_1_54)) (Nat.mul (nat_lit 18446744073709551616) ec99905_6225_1_308) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_612 e X ec_h1 ec99905_6225_1_54 ec99905_6225_1_308 (nat_lit 18446744073709551616) (ec99905_6225_1_734 e X ec_h1)

private theorem ec99905_6225_1_744 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_6225_1_352) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_621 e X ec_h1 ec99905_6225_1_352 Bool.false (nat_lit 65535999) (ec99905_6225_1_736 e X ec_h1)

private theorem ec99905_6225_1_745 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_280 ec99905_6225_1_312) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_590 e ec99905_6225_1_280 ec99905_6225_1_312 Bool.true Bool.false (ec99905_6225_1_589 e ec99905_6225_1_268 Bool.true (nat_lit 12089258140806059525884084223) (ec99905_6225_1_596 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_54 (nat_lit 0) ec99905_6225_1_254 (ec99905_6225_1_591 e) (ec99905_6225_1_655 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec99905_6225_1_589 e ec99905_6225_1_297 Bool.false (nat_lit 65535999) (ec99905_6225_1_592 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_76 (nat_lit 0) ec99905_6225_1_288 (ec99905_6225_1_591 e) (ec99905_6225_1_585 e ec99905_6225_1_67 ec99905_6225_1_76 (ec99905_6225_1_400 e) (ec99905_6225_1_647 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))

private theorem ec99905_6225_1_746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (ec99905_6225_1_237 e) ec99905_6225_1_437 → @Eq Real (ec99905_6225_1_237 e) (ec99905_6225_1_118 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_331 ec99905_6225_1_437) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_618 e X ec_h1 (ec99905_6225_1_118 e) (ec99905_6225_1_237 e) ec99905_6225_1_331 ec99905_6225_1_437 (ec99905_6225_1_737 e X ec_h1)

private theorem ec99905_6225_1_747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_563 e X ec_h1) (Nat.add ec99905_6225_1_361 ec99905_6225_1_493) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_571 e X ec_h1 ec99905_6225_1_361 ec99905_6225_1_493 Bool.false Bool.false (ec99905_6225_1_572 e X ec_h1 ec99905_6225_1_335 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_6225_1_563 e X ec_h1) (ec99905_6225_1_284 e) (ec99905_6225_1_304 e) ec99905_6225_1_204 ec99905_6225_1_194 (ec99905_6225_1_565 e X ec_h1 ec99905_6225_1_31 (ec99905_6225_1_284 e) (ec99905_6225_1_436 e X ec_h1) (ec99905_6225_1_635 e X ec_h1)) (ec99905_6225_1_566 e X ec_h1 ec99905_6225_1_11 (ec99905_6225_1_304 e) (ec99905_6225_1_248 e X ec_h1) (ec99905_6225_1_637 e X ec_h1)) (ec99905_6225_1_289 e).2)) (ec99905_6225_1_571 e X ec_h1 ec99905_6225_1_408 ec99905_6225_1_379 Bool.false Bool.false (ec99905_6225_1_572 e X ec_h1 ec99905_6225_1_403 Bool.false (nat_lit 1) (ec99905_6225_1_569 e X ec_h1 (ec99905_6225_1_245 e) (ec99905_6225_1_224 e) ec99905_6225_1_236 ec99905_6225_1_266 (ec99905_6225_1_565 e X ec_h1 ec99905_6225_1_93 (ec99905_6225_1_245 e) (ec99905_6225_1_533 e X ec_h1) (ec99905_6225_1_631 e X ec_h1)) (ec99905_6225_1_566 e X ec_h1 ec99905_6225_1_153 (ec99905_6225_1_224 e) (ec99905_6225_1_552 e X ec_h1) (ec99905_6225_1_564 e X ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_6225_1_224 e)).2)) (ec99905_6225_1_572 e X ec_h1 ec99905_6225_1_363 Bool.false (nat_lit 1) (ec99905_6225_1_569 e X ec_h1 (ec99905_6225_1_215 e X ec_h1) (ec99905_6225_1_202 e X ec_h1) ec99905_6225_1_253 ec99905_6225_1_181 (ec99905_6225_1_565 e X ec_h1 ec99905_6225_1_121 (ec99905_6225_1_215 e X ec_h1) (ec99905_6225_1_546 e X ec_h1) (ec99905_6225_1_628 e X ec_h1)) (ec99905_6225_1_566 e X ec_h1 (nat_lit 1) (ec99905_6225_1_202 e X ec_h1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) (ec99905_6225_1_640 e X ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec99905_6225_1_55 e) (ec99905_6225_1_0 X ec_h1)).2.2.1)))

private theorem ec99905_6225_1_748 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add (nat_lit 0) ec99905_6225_1_305) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_614 e X ec_h1 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_54 (nat_lit 0) ec99905_6225_1_305 (ec99905_6225_1_617 e X ec_h1) (ec99905_6225_1_733 e X ec_h1)

private theorem ec99905_6225_1_749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add (nat_lit 0) ec99905_6225_1_305) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_748 e X ec_h1 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_6225_1_750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @LE.le Real Real.instLE ec99905_6225_1_76 (ec99905_6225_1_42 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_334 ec99905_6225_1_440) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_729 e X ec_h1 (ec99905_6225_1_611 e X ec_h1 ec99905_6225_1_286 (ec99905_6225_1_42 e) (ec99905_6225_1_605 e X ec_h1) (ec99905_6225_1_610 e X ec_h1))

private theorem ec99905_6225_1_751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_334 ec99905_6225_1_440) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_750 e X ec_h1 (ec99905_6225_1_173 e ec_h0)

private theorem ec99905_6225_1_752 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.mul (Nat.succ (nat_lit 655358999)) ec99905_6225_1_502) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_621 e X ec_h1 ec99905_6225_1_502 Bool.false (nat_lit 655358999) (ec99905_6225_1_740 e X ec_h1)

private theorem ec99905_6225_1_753 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (ec99905_6225_1_226 e) ec99905_6225_1_411 → @LT.lt Real Real.instLT ec99905_6225_1_87 (ec99905_6225_1_226 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_316 ec99905_6225_1_411) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_614 e X ec_h1 ec99905_6225_1_87 (ec99905_6225_1_226 e) ec99905_6225_1_316 ec99905_6225_1_411 (ec99905_6225_1_743 e X ec_h1)

private theorem ec99905_6225_1_754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_466 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_369 ec99905_6225_1_466) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_619 e X ec_h1 ec99905_6225_1_369 ec99905_6225_1_466 Bool.false Bool.true (ec99905_6225_1_744 e X ec_h1)

private theorem ec99905_6225_1_755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_563 e X ec_h1) ec99905_6225_1_531 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_563 e X ec_h1) (Nat.add ec99905_6225_1_527 ec99905_6225_1_531) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_571 e X ec_h1 ec99905_6225_1_527 ec99905_6225_1_531 Bool.false Bool.true (ec99905_6225_1_747 e X ec_h1)

private theorem ec99905_6225_1_756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.mul (Nat.succ (nat_lit 12089239730955473962632337407)) ec99905_6225_1_315) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_621 e X ec_h1 ec99905_6225_1_315 Bool.true (nat_lit 12089239730955473962632337407) (ec99905_6225_1_749 e X ec_h1)

private theorem ec99905_6225_1_757 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_6225_1_498) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_621 e X ec_h1 ec99905_6225_1_498 Bool.false (nat_lit 65535999) (ec99905_6225_1_751 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_496 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_507 ec99905_6225_1_496) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_619 e X ec_h1 ec99905_6225_1_507 ec99905_6225_1_496 Bool.false Bool.false (ec99905_6225_1_752 e X ec_h1)

private theorem ec99905_6225_1_759 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_529 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_501 ec99905_6225_1_529) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_619 e X ec_h1 ec99905_6225_1_501 ec99905_6225_1_529 Bool.false Bool.true (ec99905_6225_1_757 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_760 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_462 ec99905_6225_1_522) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_6225_1_590 e ec99905_6225_1_462 ec99905_6225_1_522 Bool.false Bool.false (ec99905_6225_1_589 e ec99905_6225_1_455 Bool.false (nat_lit 65535999) (ec99905_6225_1_588 e ec99905_6225_1_76 (ec99905_6225_1_42 e) ec99905_6225_1_287 ec99905_6225_1_376 (ec99905_6225_1_587 e ec99905_6225_1_67 ec99905_6225_1_76 (ec99905_6225_1_400 e) (ec99905_6225_1_647 e)) (ec99905_6225_1_585 e ec99905_6225_1_207 (ec99905_6225_1_42 e) (ec99905_6225_1_574 e) (ec99905_6225_1_629 e)) (ec99905_6225_1_173 e ec_h0))) (ec99905_6225_1_589 e ec99905_6225_1_521 Bool.false (nat_lit 65535999) (ec99905_6225_1_592 e (ec99905_6225_1_275 e) (ec99905_6225_1_295 e) ec99905_6225_1_467 ec99905_6225_1_349 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_6225_1_583 e) (ec99905_6225_1_237 e) (ec99905_6225_1_42 e) ec99905_6225_1_362 ec99905_6225_1_378 (ec99905_6225_1_587 e ec99905_6225_1_189 (ec99905_6225_1_237 e) (ec99905_6225_1_557 e) (ec99905_6225_1_634 e)) (ec99905_6225_1_587 e ec99905_6225_1_207 (ec99905_6225_1_42 e) (ec99905_6225_1_574 e) (ec99905_6225_1_629 e))) (ec99905_6225_1_585 e ec99905_6225_1_177 (ec99905_6225_1_295 e) (ec99905_6225_1_544 e) (ec99905_6225_1_636 e)) (ec99905_6225_1_528 e ec_h0)))

private theorem ec99905_6225_1_761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @Eq Real (ec99905_6225_1_237 e) (ec99905_6225_1_118 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_331 ec99905_6225_1_437) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_746 e X ec_h1 (ec99905_6225_1_611 e X ec_h1 ec99905_6225_1_277 (ec99905_6225_1_237 e) (ec99905_6225_1_603 e X ec_h1) (ec99905_6225_1_632 e X ec_h1))

private theorem ec99905_6225_1_762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_331 ec99905_6225_1_437) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_761 e X ec_h1 (ec99905_6225_1_183 e)

private theorem ec99905_6225_1_763 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_458 ec99905_6225_1_464) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_590 e ec99905_6225_1_458 ec99905_6225_1_464 Bool.false Bool.false (ec99905_6225_1_589 e ec99905_6225_1_450 Bool.false (nat_lit 655359999) (ec99905_6225_1_592 e (ec99905_6225_1_226 e) (ec99905_6225_1_249 e) ec99905_6225_1_263 ec99905_6225_1_383 (ec99905_6225_1_587 e ec99905_6225_1_18 (ec99905_6225_1_226 e) ec99905_6225_1_122 (ec99905_6225_1_650 e)) (ec99905_6225_1_585 e ec99905_6225_1_214 (ec99905_6225_1_249 e) (ec99905_6225_1_576 e) (ec99905_6225_1_586 e)) (ec99905_6225_1_233 e))) (ec99905_6225_1_658 e)

private theorem ec99905_6225_1_764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) ec99905_6225_1_541 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_548 ec99905_6225_1_541) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_6225_1_590 e ec99905_6225_1_548 ec99905_6225_1_541 Bool.false Bool.true (ec99905_6225_1_760 e ec_h0)

private theorem ec99905_6225_1_765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_456 ec99905_6225_1_460) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_6225_1_687 e (ec99905_6225_1_589 e ec99905_6225_1_454 Bool.false (nat_lit 655359999) (ec99905_6225_1_588 e (ec99905_6225_1_249 e) (ec99905_6225_1_75 e) ec99905_6225_1_382 ec99905_6225_1_279 (ec99905_6225_1_587 e ec99905_6225_1_214 (ec99905_6225_1_249 e) (ec99905_6225_1_576 e) (ec99905_6225_1_586 e)) (ec99905_6225_1_585 e ec99905_6225_1_33 (ec99905_6225_1_75 e) (ec99905_6225_1_324 e) (ec99905_6225_1_648 e)) (ec99905_6225_1_413 e ec_h0)))

private theorem ec99905_6225_1_766 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_6225_1_497) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_621 e X ec_h1 ec99905_6225_1_497 Bool.false (nat_lit 65535999) (ec99905_6225_1_762 e X ec_h1)

private theorem ec99905_6225_1_767 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_6225_1_251 e) (ec99905_6225_1_282 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_327 ec99905_6225_1_412) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_596 e (ec99905_6225_1_251 e) (ec99905_6225_1_282 e) ec99905_6225_1_327 ec99905_6225_1_412 (ec99905_6225_1_593 e (ec99905_6225_1_242 e) ec99905_6225_1_317 (nat_lit 65536) (ec99905_6225_1_587 e ec99905_6225_1_156 (ec99905_6225_1_242 e) (ec99905_6225_1_524 e) (ec99905_6225_1_642 e))) (ec99905_6225_1_730 e)

private theorem ec99905_6225_1_768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_327 ec99905_6225_1_412) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_767 e (ec99905_6225_1_326 e)

private theorem ec99905_6225_1_769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.mul (Nat.succ (nat_lit 2)) ec99905_6225_1_485) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_589 e ec99905_6225_1_485 Bool.true (nat_lit 2) (ec99905_6225_1_768 e)

private theorem ec99905_6225_1_770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @Eq Real (ec99905_6225_1_197 e) (ec99905_6225_1_221 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_386 ec99905_6225_1_395) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_686 e X ec_h1 (ec99905_6225_1_661 e X ec_h1)

private theorem ec99905_6225_1_771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_386 ec99905_6225_1_395) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_770 e X ec_h1 (ec99905_6225_1_385 e)

private theorem ec99905_6225_1_772 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) ec99905_6225_1_442 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_489 ec99905_6225_1_442) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_590 e ec99905_6225_1_489 ec99905_6225_1_442 Bool.true Bool.true (ec99905_6225_1_769 e)

private theorem ec99905_6225_1_773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_6225_1_491) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_621 e X ec_h1 ec99905_6225_1_491 Bool.false (nat_lit 65535999) (ec99905_6225_1_771 e X ec_h1)

private theorem ec99905_6225_1_774 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @LE.le Real Real.instLE (ec99905_6225_1_85 X ec_h1) (ec99905_6225_1_197 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_372 ec99905_6225_1_389) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_705 e X ec_h1 (ec99905_6225_1_669 e X ec_h1)

private theorem ec99905_6225_1_775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @LE.le Real Real.instLE (ec99905_6225_1_249 e) (ec99905_6225_1_75 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_405 ec99905_6225_1_321) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_615 e X ec_h1 (ec99905_6225_1_249 e) (ec99905_6225_1_75 e) ec99905_6225_1_405 ec99905_6225_1_321 (ec99905_6225_1_608 e X ec_h1 ec99905_6225_1_209 (ec99905_6225_1_249 e) (ec99905_6225_1_556 e X ec_h1) (ec99905_6225_1_654 e X ec_h1)) (ec99905_6225_1_726 e X ec_h1)

private theorem ec99905_6225_1_776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_405 ec99905_6225_1_321) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_775 e X ec_h1 (ec99905_6225_1_413 e ec_h0)

private theorem ec99905_6225_1_777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @LE.le Real Real.instLE ec99905_6225_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_6225_1_203) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_407 ec99905_6225_1_371) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_666 e X ec_h1 (ec99905_6225_1_708 e X ec_h1)

private theorem ec99905_6225_1_778 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_407 ec99905_6225_1_371) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_777 e X ec_h1 ec99905_6225_1_142.2

private theorem ec99905_6225_1_779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_226 e) ec99905_6225_1_84) (Nat.add ec99905_6225_1_411 ec99905_6225_1_322) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_616 e X ec_h1 (ec99905_6225_1_226 e) ec99905_6225_1_84 ec99905_6225_1_411 ec99905_6225_1_322 (ec99905_6225_1_653 e X ec_h1) (ec99905_6225_1_742 e X ec_h1)

private theorem ec99905_6225_1_780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @LT.lt Real Real.instLT ec99905_6225_1_87 (ec99905_6225_1_226 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_316 ec99905_6225_1_411) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_753 e X ec_h1 (ec99905_6225_1_653 e X ec_h1)

private theorem ec99905_6225_1_781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_85 X ec_h1) (ec99905_6225_1_117 e)) (Nat.add ec99905_6225_1_373 ec99905_6225_1_384) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_703 e X ec_h1 (ec99905_6225_1_684 e X ec_h1)

private theorem ec99905_6225_1_782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.mul (Nat.succ (nat_lit 655358999)) ec99905_6225_1_471) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_621 e X ec_h1 ec99905_6225_1_471 Bool.false (nat_lit 655358999) (ec99905_6225_1_776 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.mul (Nat.succ (nat_lit 255999)) ec99905_6225_1_490) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_621 e X ec_h1 ec99905_6225_1_490 Bool.false (nat_lit 255999) (ec99905_6225_1_778 e X ec_h1)

private theorem ec99905_6225_1_784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_484 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_495 ec99905_6225_1_484) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_619 e X ec_h1 ec99905_6225_1_495 ec99905_6225_1_484 Bool.false Bool.false (ec99905_6225_1_783 e X ec_h1)

private theorem ec99905_6225_1_785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @Eq Real (ec99905_6225_1_221 e) (ec99905_6225_1_150 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_397 ec99905_6225_1_505) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_671 e X ec_h1 (ec99905_6225_1_728 e X ec_h1)

private theorem ec99905_6225_1_786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_397 ec99905_6225_1_505) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_785 e X ec_h1 (ec99905_6225_1_499 e ec_h0)

private theorem ec99905_6225_1_787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_262 ec99905_6225_1_260) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_6225_1_731 e (ec99905_6225_1_677 e ec_h0)

private theorem ec99905_6225_1_788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_6225_1_535) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_621 e X ec_h1 ec99905_6225_1_535 Bool.false (nat_lit 65535999) (ec99905_6225_1_786 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.mul (Nat.succ (nat_lit 655359996)) ec99905_6225_1_410) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_6225_1_589 e ec99905_6225_1_410 Bool.true (nat_lit 655359996) (ec99905_6225_1_787 e ec_h0)

private theorem ec99905_6225_1_790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) ec99905_6225_1_508 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_421 ec99905_6225_1_508) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_6225_1_590 e ec99905_6225_1_421 ec99905_6225_1_508 Bool.true Bool.false (ec99905_6225_1_789 e ec_h0)

private theorem ec99905_6225_1_791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_545 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_537 ec99905_6225_1_545) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_619 e X ec_h1 ec99905_6225_1_537 ec99905_6225_1_545 Bool.false Bool.false (ec99905_6225_1_788 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_213 e X ec_h1) ec99905_6225_1_223) (Nat.add ec99905_6225_1_348 ec99905_6225_1_374) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_721 e X ec_h1 (ec99905_6225_1_709 e X ec_h1)

private theorem ec99905_6225_1_793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_372 ec99905_6225_1_389) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) (hm : @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) ↦ ec99905_6225_1_774 e X ec_h1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec99905_6225_1_44 X ec_h1) (ec99905_6225_1_186 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec99905_6225_1_0 X ec_h1) (ec99905_6225_1_167 e) hm) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_6225_1_0 X ec_h1)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_6225_1_197 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_6225_1_221 e) (ec99905_6225_1_197 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec99905_6225_1_69 (ec99905_6225_1_394 e) (Nat.add ec99905_6225_1_168 ec99905_6225_1_381) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_6225_1_221 e) (nat_lit 0) (ec99905_6225_1_79 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_6225_1_417 e)) (ec99905_6225_1_415 e (nat_lit 1) (ec99905_6225_1_221 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_6225_1_558 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_6225_1_423 e ec99905_6225_1_168 ec99905_6225_1_381 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_6225_1_417 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_6225_1_88 e) (nat_lit 0) ec99905_6225_1_146 (ec99905_6225_1_422 e) (ec99905_6225_1_418 e ec99905_6225_1_37 (ec99905_6225_1_88 e) (ec99905_6225_1_307 e) (ec99905_6225_1_414 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_211 (ec99905_6225_1_88 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_192 ec99905_6225_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 404) ec99905_6225_1_36 ec99905_6225_1_298 (Nat.add ec99905_6225_1_144 ec99905_6225_1_191) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_192 (nat_lit 0) (ec99905_6225_1_49 ec99905_6225_1_7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec99905_6225_1_340) (ec99905_6225_1_341 ec99905_6225_1_7 ec99905_6225_1_192 ec99905_6225_1_129 ec99905_6225_1_339) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec99905_6225_1_340 ec99905_6225_1_144 ec99905_6225_1_191 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec99905_6225_1_340 ec99905_6225_1_92 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_6225_1_340 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_54 (nat_lit 0) ec99905_6225_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec99905_6225_1_340) (ec99905_6225_1_338 (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec99905_6225_1_503) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec99905_6225_1_340 ec99905_6225_1_80 ec99905_6225_1_192 ec99905_6225_1_107 ec99905_6225_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_6225_1_340 ec99905_6225_1_54 ec99905_6225_1_60 (nat_lit 100) (ec99905_6225_1_341 (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec99905_6225_1_503)) (ec99905_6225_1_338 ec99905_6225_1_7 ec99905_6225_1_192 ec99905_6225_1_129 ec99905_6225_1_339) ec99905_6225_1_271))) ec99905_6225_1_424) (ec99905_6225_1_392 e ec_h0))) (ec99905_6225_1_423 e ec99905_6225_1_157 ec99905_6225_1_299 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_6225_1_417 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_26 (nat_lit 0) ec99905_6225_1_128 (ec99905_6225_1_422 e) (ec99905_6225_1_418 e ec99905_6225_1_12 ec99905_6225_1_26 (ec99905_6225_1_257 e) (ec99905_6225_1_534 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 2644) ec99905_6225_1_41 ec99905_6225_1_301 (Nat.add ec99905_6225_1_145 ec99905_6225_1_208) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_26 (nat_lit 0) (ec99905_6225_1_51 ec99905_6225_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec99905_6225_1_342) (ec99905_6225_1_343 ec99905_6225_1_14 ec99905_6225_1_26 ec99905_6225_1_246 ec99905_6225_1_337) (nat_lit 255) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec99905_6225_1_342 ec99905_6225_1_145 ec99905_6225_1_208 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec99905_6225_1_342 ec99905_6225_1_104 Bool.true (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_6225_1_342 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_203 (nat_lit 0) ec99905_6225_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec99905_6225_1_342) (ec99905_6225_1_344 (nat_lit 1) ec99905_6225_1_203 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2644)) ec99905_6225_1_504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 676) ec99905_6225_1_29 ec99905_6225_1_309 (Nat.add ec99905_6225_1_140 ec99905_6225_1_206) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_203 (nat_lit 0) (ec99905_6225_1_50 ec99905_6225_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec99905_6225_1_357) (ec99905_6225_1_359 ec99905_6225_1_4 ec99905_6225_1_203 ec99905_6225_1_132 ec99905_6225_1_358) (nat_lit 99) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec99905_6225_1_357 ec99905_6225_1_140 ec99905_6225_1_206 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec99905_6225_1_357 ec99905_6225_1_99 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec99905_6225_1_357 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_54 (nat_lit 0) ec99905_6225_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec99905_6225_1_357) (ec99905_6225_1_353 (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec99905_6225_1_512) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_6225_1_54 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_6225_1_357 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec99905_6225_1_54) ec99905_6225_1_218 ec99905_6225_1_101 ec99905_6225_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_6225_1_357 ec99905_6225_1_54 ec99905_6225_1_73 (nat_lit 69) (ec99905_6225_1_359 (nat_lit 1) ec99905_6225_1_54 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec99905_6225_1_512)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec99905_6225_1_357 ec99905_6225_1_203 ec99905_6225_1_102 (nat_lit 100) (ec99905_6225_1_353 ec99905_6225_1_4 ec99905_6225_1_203 ec99905_6225_1_132 ec99905_6225_1_358)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec99905_6225_1_342 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 405) ec99905_6225_1_203) ec99905_6225_1_45 ec99905_6225_1_97 ec99905_6225_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_6225_1_342 ec99905_6225_1_203 ec99905_6225_1_62 (nat_lit 405) (ec99905_6225_1_343 (nat_lit 1) ec99905_6225_1_203 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2644)) ec99905_6225_1_504)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec99905_6225_1_342 ec99905_6225_1_26 ec99905_6225_1_95 (nat_lit 256) (ec99905_6225_1_344 ec99905_6225_1_14 ec99905_6225_1_26 ec99905_6225_1_246 ec99905_6225_1_337)) ec99905_6225_1_142.1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_6225_1_417 e) (ec99905_6225_1_150 e) (ec99905_6225_1_221 e) ec99905_6225_1_238 ec99905_6225_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_6225_1_417 e) (ec99905_6225_1_88 e) ec99905_6225_1_26 ec99905_6225_1_151 ec99905_6225_1_123 (ec99905_6225_1_415 e ec99905_6225_1_37 (ec99905_6225_1_88 e) (ec99905_6225_1_307 e) (ec99905_6225_1_414 e)) (ec99905_6225_1_415 e ec99905_6225_1_12 ec99905_6225_1_26 (ec99905_6225_1_257 e) (ec99905_6225_1_534 e))) (ec99905_6225_1_418 e (nat_lit 1) (ec99905_6225_1_221 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_6225_1_558 e)) (ec99905_6225_1_499 e ec_h0))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec99905_6225_1_197 e) (ec99905_6225_1_221 e) (ec99905_6225_1_385 e)))))

private theorem ec99905_6225_1_794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @LT.lt Real Real.instLT ec99905_6225_1_218 ec99905_6225_1_83 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_375 ec99905_6225_1_313) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_720 e X ec_h1 (ec99905_6225_1_741 e X ec_h1)

private theorem ec99905_6225_1_795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_375 ec99905_6225_1_313) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_794 e X ec_h1 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec99905_6225_1_796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_6225_1_295 e)) (ec99905_6225_1_302 ec99905_6225_1_264) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (Nat.add (Nat.add ec99905_6225_1_627 ec99905_6225_1_630) (Nat.mul (Nat.succ n) (Nat.add (ec99905_6225_1_302 ec99905_6225_1_264) (Nat.add ec99905_6225_1_348 ec99905_6225_1_374))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (Nat.add ec99905_6225_1_627 ec99905_6225_1_630) Bool.true → @LT.lt Real Real.instLT (ec99905_6225_1_377 e X ec_h1) (ec99905_6225_1_295 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1) (Nat.add ec99905_6225_1_627 ec99905_6225_1_630) (ec99905_6225_1_377 e X ec_h1) (ec99905_6225_1_295 e) (Nat.add ec99905_6225_1_348 ec99905_6225_1_374) (ec99905_6225_1_302 ec99905_6225_1_264) (ec99905_6225_1_792 e X ec_h1)

private theorem ec99905_6225_1_797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_6225_1_481) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) (hm : @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) ↦ ec99905_6225_1_621 e X ec_h1 ec99905_6225_1_481 Bool.false (nat_lit 65535999) (ec99905_6225_1_793 e ec_h0 X ec_h1 hm)

private theorem ec99905_6225_1_798 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.mul (Nat.succ (nat_lit 1694719)) ec99905_6225_1_465) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_621 e X ec_h1 ec99905_6225_1_465 Bool.true (nat_lit 1694719) (ec99905_6225_1_795 e X ec_h1)

private theorem ec99905_6225_1_799 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_457 ec99905_6225_1_530) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_6225_1_679 e (ec99905_6225_1_765 e ec_h0)

private theorem ec99905_6225_1_800 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_6225_1_607 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_75 e) ec99905_6225_1_84) (Nat.add ec99905_6225_1_321 ec99905_6225_1_322) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_738 e X ec_h1 (ec99905_6225_1_742 e X ec_h1)

private theorem ec99905_6225_1_801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @LT.lt Real Real.instLT (ec99905_6225_1_251 e) (ec99905_6225_1_282 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_426 ec99905_6225_1_483) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_614 e X ec_h1 (ec99905_6225_1_251 e) (ec99905_6225_1_282 e) ec99905_6225_1_426 ec99905_6225_1_483 (ec99905_6225_1_612 e X ec_h1 (ec99905_6225_1_242 e) ec99905_6225_1_416 (nat_lit 65536) (ec99905_6225_1_608 e X ec_h1 ec99905_6225_1_235 (ec99905_6225_1_242 e) (ec99905_6225_1_577 e X ec_h1) (ec99905_6225_1_646 e X ec_h1))) (ec99905_6225_1_779 e X ec_h1)

private theorem ec99905_6225_1_802 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_426 ec99905_6225_1_483) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_801 e X ec_h1 (ec99905_6225_1_326 e)

private theorem ec99905_6225_1_803 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) ec99905_6225_1_582 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_555 ec99905_6225_1_582) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_6225_1_590 e ec99905_6225_1_555 ec99905_6225_1_582 Bool.false Bool.true (ec99905_6225_1_799 e ec_h0)

private theorem ec99905_6225_1_804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_445 ec99905_6225_1_532) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_724 e (ec99905_6225_1_763 e)

private theorem ec99905_6225_1_805 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_516 ec99905_6225_1_500) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_723 e X ec_h1 (ec99905_6225_1_766 e X ec_h1)

private theorem ec99905_6225_1_806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (Nat.add (Nat.add ec99905_6225_1_627 ec99905_6225_1_630) (Nat.mul (Nat.succ n) (Nat.add (ec99905_6225_1_302 ec99905_6225_1_264) (Nat.add ec99905_6225_1_348 ec99905_6225_1_374))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (Nat.add ec99905_6225_1_627 ec99905_6225_1_630) Bool.true → @LT.lt Real Real.instLT (ec99905_6225_1_377 e X ec_h1) (ec99905_6225_1_295 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_796 e X ec_h1 (ec99905_6225_1_608 e X ec_h1 ec99905_6225_1_264 (ec99905_6225_1_295 e) (ec99905_6225_1_599 e X ec_h1) (ec99905_6225_1_639 e X ec_h1))

private theorem ec99905_6225_1_807 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (Nat.add (Nat.add ec99905_6225_1_627 ec99905_6225_1_630) (Nat.mul (Nat.succ (nat_lit 65535999)) (Nat.add (ec99905_6225_1_302 ec99905_6225_1_264) (Nat.add ec99905_6225_1_348 ec99905_6225_1_374))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (Nat.add ec99905_6225_1_627 ec99905_6225_1_630) Bool.true → @LT.lt Real Real.instLT (ec99905_6225_1_377 e X ec_h1) (ec99905_6225_1_295 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_806 e X ec_h1 (nat_lit 65535999)

private theorem ec99905_6225_1_808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48356958923821895866628415680) ec99905_6225_1_294 (ec99905_6225_1_606 e X ec_h1)) (Nat.add ec99905_6225_1_627 ec99905_6225_1_630) Bool.true → @LT.lt Real Real.instLT (ec99905_6225_1_377 e X ec_h1) (ec99905_6225_1_295 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_807 e X ec_h1 ((by decide +kernel))

private theorem ec99905_6225_1_809 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_316 ec99905_6225_1_411) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_780 e X ec_h1 (ec99905_6225_1_677 e ec_h0)

private theorem ec99905_6225_1_810 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.mul (Nat.succ (nat_lit 655358998)) ec99905_6225_1_482) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_621 e X ec_h1 ec99905_6225_1_482 Bool.true (nat_lit 655358998) (ec99905_6225_1_809 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_811 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_554 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_486 ec99905_6225_1_554) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_619 e X ec_h1 ec99905_6225_1_486 ec99905_6225_1_554 Bool.true Bool.false (ec99905_6225_1_810 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_812 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_489 ec99905_6225_1_442) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_772 e (ec99905_6225_1_745 e)

private theorem ec99905_6225_1_813 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @LE.le Real Real.instLE (ec99905_6225_1_213 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_85 X ec_h1) (ec99905_6225_1_117 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_345 ec99905_6225_1_473) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_722 e X ec_h1 (ec99905_6225_1_781 e X ec_h1)

private theorem ec99905_6225_1_814 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) ec99905_6225_1_551 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_536 ec99905_6225_1_551) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_590 e ec99905_6225_1_536 ec99905_6225_1_551 Bool.true Bool.true (ec99905_6225_1_812 e)

private theorem ec99905_6225_1_815 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_537 ec99905_6225_1_545) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_791 e ec_h0 X ec_h1 (ec99905_6225_1_690 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_816 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_507 ec99905_6225_1_496) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_758 e X ec_h1 (ec99905_6225_1_773 e X ec_h1)

private theorem ec99905_6225_1_817 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_578 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_579 ec99905_6225_1_578) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_619 e X ec_h1 ec99905_6225_1_579 ec99905_6225_1_578 Bool.false Bool.true (ec99905_6225_1_815 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_818 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_553 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_550 ec99905_6225_1_553) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_619 e X ec_h1 ec99905_6225_1_550 ec99905_6225_1_553 Bool.false Bool.false (ec99905_6225_1_816 e X ec_h1)

private theorem ec99905_6225_1_819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_6225_1_117 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_75 e) ec99905_6225_1_84) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_387 ec99905_6225_1_449) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_699 e X ec_h1 (ec99905_6225_1_800 e X ec_h1)

private theorem ec99905_6225_1_820 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_387 ec99905_6225_1_449) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_819 e X ec_h1 ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_6225_1_75 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_6225_1_249 e) (ec99905_6225_1_75 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_6225_1_226 e) (ec99905_6225_1_249 e) (ec99905_6225_1_160 e) (ec99905_6225_1_446 e)) (ec99905_6225_1_413 e ec_h0)))

private theorem ec99905_6225_1_821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.mul (Nat.succ (nat_lit 999)) ec99905_6225_1_517) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_621 e X ec_h1 ec99905_6225_1_517 Bool.true (nat_lit 999) (ec99905_6225_1_820 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_336 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_518 ec99905_6225_1_336) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_619 e X ec_h1 ec99905_6225_1_518 ec99905_6225_1_336 Bool.true Bool.true (ec99905_6225_1_821 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_823 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_369 ec99905_6225_1_466) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_754 e X ec_h1 (ec99905_6225_1_798 e X ec_h1)

private theorem ec99905_6225_1_824 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_495 ec99905_6225_1_484) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_784 e X ec_h1 (ec99905_6225_1_782 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_825 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_501 ec99905_6225_1_529) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_759 e ec_h0 X ec_h1 (ec99905_6225_1_802 e X ec_h1)

private theorem ec99905_6225_1_826 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_345 ec99905_6225_1_473) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_813 e X ec_h1 (ec99905_6225_1_698 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_827 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_560 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_547 ec99905_6225_1_560) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_619 e X ec_h1 ec99905_6225_1_547 ec99905_6225_1_560 Bool.false Bool.true (ec99905_6225_1_824 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_828 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_6225_1_523) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_621 e X ec_h1 ec99905_6225_1_523 Bool.false (nat_lit 65535999) (ec99905_6225_1_826 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_829 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_487 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_525 ec99905_6225_1_487) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_619 e X ec_h1 ec99905_6225_1_525 ec99905_6225_1_487 Bool.false Bool.false (ec99905_6225_1_828 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_830 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_518 ec99905_6225_1_336) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_822 e ec_h0 X ec_h1 (ec99905_6225_1_756 e X ec_h1)

private theorem ec99905_6225_1_831 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_519 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_538 ec99905_6225_1_519) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_619 e X ec_h1 ec99905_6225_1_538 ec99905_6225_1_519 Bool.true Bool.true (ec99905_6225_1_830 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_832 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_536 ec99905_6225_1_551) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_814 e (ec99905_6225_1_804 e)

private theorem ec99905_6225_1_833 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) ec99905_6225_1_623 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_583 e) (Nat.add ec99905_6225_1_597 ec99905_6225_1_623) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_6225_1_590 e ec99905_6225_1_597 ec99905_6225_1_623 Bool.true Bool.true (ec99905_6225_1_832 e)

private theorem ec99905_6225_1_834 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_550 ec99905_6225_1_553) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_818 e X ec_h1 (ec99905_6225_1_805 e X ec_h1)

private theorem ec99905_6225_1_835 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_525 ec99905_6225_1_487) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) (hm : @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) ↦ ec99905_6225_1_829 e ec_h0 X ec_h1 (ec99905_6225_1_797 e ec_h0 X ec_h1 hm)

private theorem ec99905_6225_1_836 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_547 ec99905_6225_1_560) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_827 e ec_h0 X ec_h1 (ec99905_6225_1_825 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_837 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_626 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_602 ec99905_6225_1_626) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_619 e X ec_h1 ec99905_6225_1_602 ec99905_6225_1_626 Bool.true Bool.true (ec99905_6225_1_836 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_838 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_538 ec99905_6225_1_519) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_831 e ec_h0 X ec_h1 (ec99905_6225_1_823 e X ec_h1)

private theorem ec99905_6225_1_839 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_601 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_575 ec99905_6225_1_601) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_619 e X ec_h1 ec99905_6225_1_575 ec99905_6225_1_601 Bool.true Bool.false (ec99905_6225_1_838 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_840 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_486 ec99905_6225_1_554) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) (hm : @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) ↦ ec99905_6225_1_811 e ec_h0 X ec_h1 (ec99905_6225_1_835 e ec_h0 X ec_h1 hm)

private theorem ec99905_6225_1_841 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_579 ec99905_6225_1_578) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) (hm : @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) ↦ ec99905_6225_1_817 e ec_h0 X ec_h1 (ec99905_6225_1_840 e ec_h0 X ec_h1 hm)

private theorem ec99905_6225_1_842 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_575 ec99905_6225_1_601) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_839 e ec_h0 X ec_h1 (ec99905_6225_1_834 e X ec_h1)

private theorem ec99905_6225_1_843 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) ec99905_6225_1_630 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_627 ec99905_6225_1_630) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_619 e X ec_h1 ec99905_6225_1_627 ec99905_6225_1_630 Bool.true Bool.true (ec99905_6225_1_842 e ec_h0 X ec_h1)

private theorem ec99905_6225_1_844 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_602 ec99905_6225_1_626) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) (hm : @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) ↦ ec99905_6225_1_837 e ec_h0 X ec_h1 (ec99905_6225_1_841 e ec_h0 X ec_h1 hm)

private theorem ec99905_6225_1_845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_607 e X ec_h1) (Nat.add ec99905_6225_1_627 ec99905_6225_1_630) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) (hm : @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) ↦ ec99905_6225_1_843 e ec_h0 X ec_h1 (ec99905_6225_1_844 e ec_h0 X ec_h1 hm)

private theorem ec99905_6225_1_846 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) → @LT.lt Real Real.instLT (ec99905_6225_1_377 e X ec_h1) (ec99905_6225_1_295 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) (hm : @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) ↦ ec99905_6225_1_808 e X ec_h1 (ec99905_6225_1_845 e ec_h0 X ec_h1 hm)

private theorem ec99905_6225_1_847 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_6225_1_284 e) (ec99905_6225_1_216 e X ec_h1) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) (hm : @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_6225_1_284 e) (ec99905_6225_1_216 e X ec_h1)) (ec99905_6225_1_295 e) (ec99905_6225_1_377 e X ec_h1) (ec99905_6225_1_320 e (ec99905_6225_1_202 e X ec_h1) (ec99905_6225_1_509 e ec_h0)) (ec99905_6225_1_846 e ec_h0 X ec_h1 hm)

private theorem ec99905_6225_1_848 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) → @LT.lt Real Real.instLT (ec99905_6225_1_216 e X ec_h1) (ec99905_6225_1_284 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) (hm : @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_6225_1_284 e) (ec99905_6225_1_216 e X ec_h1) (ec99905_6225_1_847 e ec_h0 X ec_h1 hm)

private theorem ec99905_6225_1_849 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_563 e X ec_h1) (Nat.add ec99905_6225_1_193 ec99905_6225_1_201) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) (hm : @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) ↦ ec99905_6225_1_568 e X ec_h1 (ec99905_6225_1_216 e X ec_h1) (ec99905_6225_1_284 e) ec99905_6225_1_193 ec99905_6225_1_201 (ec99905_6225_1_570 e X ec_h1 (ec99905_6225_1_202 e X ec_h1) ec99905_6225_1_178 (nat_lit 2) (ec99905_6225_1_565 e X ec_h1 (nat_lit 1) (ec99905_6225_1_202 e X ec_h1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) (ec99905_6225_1_640 e X ec_h1))) (ec99905_6225_1_638 e X ec_h1) (ec99905_6225_1_848 e ec_h0 X ec_h1 hm)

private theorem ec99905_6225_1_850 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_6225_1_162 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_565 e X ec_h1

private theorem ec99905_6225_1_853 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_6225_1_162 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_566 e X ec_h1

private theorem ec99905_6225_1_854 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_563 e X ec_h1) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_563 e X ec_h1) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_563 e X ec_h1) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_571 e X ec_h1

private theorem ec99905_6225_1_856 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_563 e X ec_h1) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_6225_1_563 e X ec_h1) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_572 e X ec_h1

private theorem ec99905_6225_1_857 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1) ec99905_6225_1_93 (ec99905_6225_1_533 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) ↦ ec99905_6225_1_633 e X ec_h1

private theorem ec99905_6225_1_859 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_6225_1_390 e X ec_h1) (ec99905_6225_1_292 e)) → @LT.lt Real Real.instLT (ec99905_6225_1_292 e) (ec99905_6225_1_855 e X ec_h1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (X : Type) (ec_h1 : Fintype X) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_6225_1_390 e X ec_h1) (ec99905_6225_1_292 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec99905_6225_1_855 e X ec_h1) (ec99905_6225_1_292 e) h

private theorem ec99905_6225_1_860 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (X : Type) (ec_h1 : Fintype X), @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_6225_1_390 e X ec_h1) (ec99905_6225_1_292 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (X : Type) (ec_h1 : Fintype X) (hm : @LE.le Nat instLENat (@Fintype.card X ec_h1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_6225_1_390 e X ec_h1) (ec99905_6225_1_292 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 48357032563224238113956823040) ec99905_6225_1_241 (ec99905_6225_1_580 e) (Nat.add ec99905_6225_1_597 ec99905_6225_1_623) (ec99905_6225_1_833 e (ec99905_6225_1_803 e ec_h0 (ec99905_6225_1_764 e ec_h0 (ec99905_6225_1_790 e ec_h0 (ec99905_6225_1_589 e ec99905_6225_1_506 Bool.false (nat_lit 65535999) (ec99905_6225_1_732 e (ec99905_6225_1_320 e (ec99905_6225_1_224 e) (ec99905_6225_1_509 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 56) ec99905_6225_1_162 (ec99905_6225_1_561 e X ec_h1) (Nat.add ec99905_6225_1_527 ec99905_6225_1_531) (ec99905_6225_1_284 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_6225_1_224 e)) ec99905_6225_1_201 (Nat.mul (nat_lit 2) ec99905_6225_1_267) (ec99905_6225_1_638 e X ec_h1) (ec99905_6225_1_570 e X ec_h1 (ec99905_6225_1_224 e) ec99905_6225_1_267 (nat_lit 2) (ec99905_6225_1_850 e X ec_h1 ec99905_6225_1_153 (ec99905_6225_1_224 e) (ec99905_6225_1_552 e X ec_h1) (ec99905_6225_1_564 e X ec_h1))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec99905_6225_1_755 e X ec_h1 (ec99905_6225_1_854 e X ec_h1 ec99905_6225_1_370 ec99905_6225_1_510 Bool.true Bool.true (ec99905_6225_1_856 e X ec_h1 ec99905_6225_1_346 Bool.true (nat_lit 1) (ec99905_6225_1_568 e X ec_h1 (ec99905_6225_1_304 e) (ec99905_6225_1_858 e X ec_h1) ec99905_6225_1_195 ec99905_6225_1_225 (ec99905_6225_1_850 e X ec_h1 ec99905_6225_1_11 (ec99905_6225_1_304 e) (ec99905_6225_1_248 e X ec_h1) (ec99905_6225_1_637 e X ec_h1)) (ec99905_6225_1_853 e X ec_h1 ec99905_6225_1_58 (ec99905_6225_1_858 e X ec_h1) (ec99905_6225_1_851 e X ec_h1) (ec99905_6225_1_857 e X ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec99905_6225_1_292 e) (ec99905_6225_1_855 e X ec_h1) (ec99905_6225_1_859 e X ec_h1 h) (ec99905_6225_1_293 e)))) (ec99905_6225_1_854 e X ec_h1 ec99905_6225_1_453 ec99905_6225_1_329 Bool.false Bool.true (ec99905_6225_1_856 e X ec_h1 ec99905_6225_1_448 Bool.false (nat_lit 1) (ec99905_6225_1_569 e X ec_h1 (ec99905_6225_1_858 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_6225_1_245 e) (ec99905_6225_1_852 e X ec_h1)) ec99905_6225_1_217 ec99905_6225_1_396 (ec99905_6225_1_850 e X ec_h1 ec99905_6225_1_58 (ec99905_6225_1_858 e X ec_h1) (ec99905_6225_1_851 e X ec_h1) (ec99905_6225_1_857 e X ec_h1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_6225_1_563 e X ec_h1) (ec99905_6225_1_245 e) (ec99905_6225_1_852 e X ec_h1) ec99905_6225_1_239 ec99905_6225_1_255 (ec99905_6225_1_853 e X ec_h1 ec99905_6225_1_93 (ec99905_6225_1_245 e) (ec99905_6225_1_533 e X ec_h1) (ec99905_6225_1_631 e X ec_h1)) (ec99905_6225_1_853 e X ec_h1 ec99905_6225_1_121 (ec99905_6225_1_852 e X ec_h1) (ec99905_6225_1_546 e X ec_h1) (ec99905_6225_1_628 e X ec_h1))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_6225_1_232 e) (ec99905_6225_1_210 e X ec_h1)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_6225_1_292 e) (ec99905_6225_1_855 e X ec_h1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_6225_1_292 e) (ec99905_6225_1_293 e)) (ec99905_6225_1_859 e X ec_h1 h))))) (ec99905_6225_1_849 e ec_h0 X ec_h1 hm)))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma mon_quota (X : Type) [Fintype X] {d : ℕ} (hd : d ≤ e.deg)
    (hm : Fintype.card X ≤ 3 * e.s) :
    (Fintype.card (Mon X d) : ℝ) ≤ exp e.quota :=
  (e.format_mon X hd hm).trans (by 
                                     exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_6225_1_390 e X ec_h1) (ec99905_6225_1_292 e)) (ec99905_6225_1_860 e ec_h0 X ec_h1 hm))))

lemma M_quota_s841_oai {d} (hd : d ≤ e.deg) :
    (Fintype.card (e.M d) : ℝ) ≤ exp e.quota :=
  e.mon_quota _ hd (by rw [mem_card]; have := e.valid.b_le; omega)

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.M_quota_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.M_quota_s841_oai
