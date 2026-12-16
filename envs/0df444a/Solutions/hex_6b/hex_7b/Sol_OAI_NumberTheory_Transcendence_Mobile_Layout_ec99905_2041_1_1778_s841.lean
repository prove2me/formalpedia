-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_2041_1_1778_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T13:00:19.78276+00:00
-- url     : https://prove2.me/submissions/db67326b-3fdf-41e2-a607-777a1862e218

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
import Definitions.hex_cc.hex_24.Def_OAIQ841OZ009
import Definitions.hex_87.hex_a7.Def_OAIQ841OZ011
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_42.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_0a.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s841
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
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_41.hex_e8.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale_s841
import Theorems.hex_ec.hex_ef.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large_s841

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

private theorem L_lt (hx : 0 < x) (h : x < y) : L b x < L b y := by
  rw [L_eq, L_eq]
  exact (div_lt_div_iff_of_pos_right (den_pos b)).mpr (Real.log_lt_log hx h)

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

theorem compareLt (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) < swell n (sgn sy y)) :
    amount b m x < amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans h))]
  exact L_lt h0 h

local infixl:65 " +ₗ " => RealTerm.add

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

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

theorem natLt (a b : ℕ) (h : a < b) : (a : ℝ) < b ∧ RealTerm.add a 1 ≤ b := by
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [RealTerm.add]
  exact_mod_cast (show a + 1 ≤ b by omega)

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

theorem add (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) : d * (x + y) = a + b := by rw [mul_add, e, f]
theorem scale (d : ℝ) (n : Nat) (x y : ℝ) (e : d * x = y) : d * (n * x) = n * y := by rw [mul_left_comm, e]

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
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

lemma bScale : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k ∧ 1 ≤ e.ℓ ∧
    0 < Fintype.card e.B ∧ Fintype.card e.B ≤ e.s :=
  ⟨e.large_s841, e.valid.k_ge, e.ellScale_s841.2.2, e.valid.b_pos, e.valid.b_le⟩

private theorem ec99905_2041_1_14 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_2041_1_40 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_14 e ec_h0).2

private theorem ec99905_2041_1_41 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_14 e ec_h0).1

private theorem ec99905_2041_1_43 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_40 e ec_h0).2

private theorem ec99905_2041_1_44 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_40 e ec_h0).1

private theorem ec99905_2041_1_76 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_2041_1_85 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_2041_1_64 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec99905_2041_1_64 e)) (@Nat.cast Real Real.instNatCast n)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec99905_2041_1_64 e)

private theorem ec99905_2041_1_90 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_64 e))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_64 e)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_64 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_2041_1_64 e)

private theorem ec99905_2041_1_96 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec99905_2041_1_49 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec99905_2041_1_49) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec99905_2041_1_49) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_2041_1_49

private theorem ec99905_2041_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec99905_2041_1_93 e)

private theorem ec99905_2041_1_158 :
    ∀ (y : Real), @LE.le Real Real.instLE ec99905_2041_1_88 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec99905_2041_1_88 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_2041_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_2041_1_88

private theorem ec99905_2041_1_179 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) ec99905_2041_1_124) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_124 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 18446744073709591462088) ec99905_2041_1_124

private theorem ec99905_2041_1_182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) y) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec99905_2041_1_138 e)

private theorem ec99905_2041_1_184 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) ec99905_2041_1_124), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 s ec99905_2041_1_124 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 18446744073709591462088) ec99905_2041_1_124

private theorem ec99905_2041_1_186 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) ec99905_2041_1_130), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 s ec99905_2041_1_130 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 737869762948382064684) ec99905_2041_1_130

private theorem ec99905_2041_1_192 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) ec99905_2041_1_124) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 18446744073709591462088) ec99905_2041_1_124 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 18446744073709591462088) ec99905_2041_1_124

private theorem ec99905_2041_1_197 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) ec99905_2041_1_130) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 737869762948382064684) ec99905_2041_1_130 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 737869762948382064684) ec99905_2041_1_130

private theorem ec99905_2041_1_198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) y) b → @Eq Real x y → @Eq Real a b :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_2041_1_138 e)

private theorem ec99905_2041_1_200 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec99905_2041_1_156 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec99905_2041_1_156 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 ec99905_2041_1_156

private theorem ec99905_2041_1_203 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) ec99905_2041_1_130) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 737869762948382064684) ec99905_2041_1_130

private theorem ec99905_2041_1_204 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) ec99905_2041_1_124) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_124 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 18446744073709591462088) ec99905_2041_1_124

private theorem ec99905_2041_1_209 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec99905_2041_1_163 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec99905_2041_1_163 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 ec99905_2041_1_163

private theorem ec99905_2041_1_221 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) ec99905_2041_1_130) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_130 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 737869762948382064684) ec99905_2041_1_130

private theorem ec99905_2041_1_228 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_2041_1_167 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_2041_1_167 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec99905_2041_1_167

private theorem ec99905_2041_1_233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_2041_1_138 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_2041_1_138 e)

private theorem ec99905_2041_1_236 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) ec99905_2041_1_124) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 18446744073709591462088) ec99905_2041_1_124

private theorem ec99905_2041_1_241 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) ec99905_2041_1_130) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_130 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 737869762948382064684) ec99905_2041_1_130

private theorem ec99905_2041_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_138 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_2041_1_138 e)

private theorem ec99905_2041_1_261 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_139 → @LE.le Real Real.instLE ec99905_2041_1_139 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_139

private theorem ec99905_2041_1_268 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_152 → @LT.lt Real Real.instLT ec99905_2041_1_152 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_152

private theorem ec99905_2041_1_339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_2041_1_64 e) ec99905_2041_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec99905_2041_1_64 e)) (@Nat.cast Real Real.instNatCast ec99905_2041_1_62)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_85 e ec99905_2041_1_62

private theorem ec99905_2041_1_352 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_139 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_2041_1_139 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec99905_2041_1_423 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_84 e) ec99905_2041_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_2041_1_84 e) ec99905_2041_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1

private theorem ec99905_2041_1_457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec99905_2041_1_49) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_64 e))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec99905_2041_1_49) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_64 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_96 (ec99905_2041_1_64 e) (ec99905_2041_1_43 e ec_h0).2.1

private theorem ec99905_2041_1_458 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) ec99905_2041_1_62)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) ec99905_2041_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_2041_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) ec99905_2041_1_62) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_2041_1_93 e) ec99905_2041_1_62 ((by decide +kernel))).2

private theorem ec99905_2041_1_459 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_84 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_84 e) ec99905_2041_1_70)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_84 e) ec99905_2041_1_70)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_2041_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_84 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_84 e) → @LE.le Real Real.instLE (ec99905_2041_1_84 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_84 e) ec99905_2041_1_70) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_2041_1_84 e) ec99905_2041_1_70 ((by decide +kernel))).2

private theorem ec99905_2041_1_460 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 (ec99905_2041_1_13 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec99905_2041_1_43 e ec_h0).1

private theorem ec99905_2041_1_490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) y) b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_2041_1_154 e) y)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) a b) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)

private theorem ec99905_2041_1_493 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) ec99905_2041_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_2041_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_458 e).2.1

private theorem ec99905_2041_1_498 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_138 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_154 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_138 e) → @LT.lt Real Real.instLT (ec99905_2041_1_154 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_2041_1_138 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_154 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_2041_1_138 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_2041_1_154 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_138 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_154 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_138 e) → @LE.le Real Real.instLE (ec99905_2041_1_154 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_138 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_154 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_138 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_2041_1_154 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_138 e) → @LE.le Real Real.instLE (ec99905_2041_1_138 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_154 e) → @LE.le Real Real.instLE (ec99905_2041_1_154 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_138 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_154 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_138 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_154 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)

private theorem ec99905_2041_1_515 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_138 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_154 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_138 e) → @LE.le Real Real.instLE (ec99905_2041_1_154 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_138 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_154 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_138 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_2041_1_154 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_138 e) → @LE.le Real Real.instLE (ec99905_2041_1_138 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_154 e) → @LE.le Real Real.instLE (ec99905_2041_1_154 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_138 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_154 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_138 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_154 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_498 e).2.2.2.2

private theorem ec99905_2041_1_518 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_2041_1_504)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_2041_1_504)) ec99905_2041_1_504) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_2041_1_504

private theorem ec99905_2041_1_520 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_2041_1_504) :=
  ec99905_2041_1_518.1

private theorem ec99905_2041_1_523 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_517 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_517 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_2041_1_517 e)

private theorem ec99905_2041_1_531 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_521 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec99905_2041_1_521 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_2041_1_521 e)

private theorem ec99905_2041_1_550 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_548 e) (ec99905_2041_1_548 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_2041_1_548 e)

private theorem ec99905_2041_1_554 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_2041_1_155) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) ec99905_2041_1_88)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_2041_1_155 ec99905_2041_1_88 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_2041_1_62)

private theorem ec99905_2041_1_562 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_2041_1_545 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_2041_1_545 e))) (ec99905_2041_1_545 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_2041_1_545 e)

private theorem ec99905_2041_1_563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_534 e) (ec99905_2041_1_534 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_2041_1_534 e)

private theorem ec99905_2041_1_566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_2041_1_545 e))) (ec99905_2041_1_545 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_562 e).2

private theorem ec99905_2041_1_567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_2041_1_545 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_562 e).1

private theorem ec99905_2041_1_588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_471 e))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_471 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_471 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec99905_2041_1_471 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_471 e)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_471 e)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_471 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_157 e (ec99905_2041_1_471 e)).2

private theorem ec99905_2041_1_591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_471 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_471 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_588 e).2.1

private theorem ec99905_2041_1_608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LT.lt Real Real.instLT (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)

private theorem ec99905_2041_1_621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_608 e).2.2.2.2

private theorem ec99905_2041_1_627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26210205700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26210205700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26210205700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_67 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e)

private theorem ec99905_2041_1_629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e) ec99905_2041_1_67 (ec99905_2041_1_551 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e)

private theorem ec99905_2041_1_631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26210205700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26210205700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26210205700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_67 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e)

private theorem ec99905_2041_1_639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_635 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_635 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_635 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_635 e)

private theorem ec99905_2041_1_662 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_152 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_2041_1_152 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_2041_1_152 ec99905_2041_1_88 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_2041_1_49))

private theorem ec99905_2041_1_761 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703

private theorem ec99905_2041_1_763 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703 ec99905_2041_1_73 ec99905_2041_1_703 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703

private theorem ec99905_2041_1_764 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703

private theorem ec99905_2041_1_768 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_765 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_765 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_2041_1_765

private theorem ec99905_2041_1_771 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_765 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_765 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec99905_2041_1_765

private theorem ec99905_2041_1_882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_552 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_2041_1_552 e) (ec99905_2041_1_93 e) (ec99905_2041_1_44 e ec_h0) (ec99905_2041_1_567 e)

private theorem ec99905_2041_1_883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_93 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_552 e) (ec99905_2041_1_93 e) (ec99905_2041_1_567 e) (ec99905_2041_1_44 e ec_h0)

private theorem ec99905_2041_1_893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_835 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_835 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_130 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_221 (ec99905_2041_1_835 e)

private theorem ec99905_2041_1_894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_835 e) ec99905_2041_1_130 (ec99905_2041_1_835 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_186 (ec99905_2041_1_835 e)

private theorem ec99905_2041_1_897 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_835 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_835 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_203 (ec99905_2041_1_835 e)

private theorem ec99905_2041_1_899 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_835 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_835 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_130 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_241 (ec99905_2041_1_835 e)

private theorem ec99905_2041_1_901 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_896 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_896 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_896 e)

private theorem ec99905_2041_1_902 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_849 e) ec99905_2041_1_130 (ec99905_2041_1_849 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_186 (ec99905_2041_1_849 e)

private theorem ec99905_2041_1_903 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_849 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_849 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_130 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_221 (ec99905_2041_1_849 e)

private theorem ec99905_2041_1_904 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_849 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_849 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_203 (ec99905_2041_1_849 e)

private theorem ec99905_2041_1_908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_105 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e)

private theorem ec99905_2041_1_909 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e)

private theorem ec99905_2041_1_911 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_849 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064684) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_849 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_130 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_241 (ec99905_2041_1_849 e)

private theorem ec99905_2041_1_912 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_105 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e)

private theorem ec99905_2041_1_913 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) ec99905_2041_1_105 (ec99905_2041_1_851 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e)

private theorem ec99905_2041_1_914 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_906 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_906 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_906 e)

private theorem ec99905_2041_1_915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_905 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_905 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_905 e)

private theorem ec99905_2041_1_918 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_154 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_268 (ec99905_2041_1_154 e) ec99905_2041_1_662 (ec99905_2041_1_457 e ec_h0).1

private theorem ec99905_2041_1_920 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_84 e) ec99905_2041_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_459 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_514 (ec99905_2041_1_84 e) ec99905_2041_1_520 (ec99905_2041_1_41 e ec_h0))

private theorem ec99905_2041_1_928 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_910 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_910 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_204 (ec99905_2041_1_910 e)

private theorem ec99905_2041_1_929 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_910 e) ec99905_2041_1_124 (ec99905_2041_1_910 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_184 (ec99905_2041_1_910 e)

private theorem ec99905_2041_1_931 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_910 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_910 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_179 (ec99905_2041_1_910 e)

private theorem ec99905_2041_1_932 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_910 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_910 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_236 (ec99905_2041_1_910 e)

private theorem ec99905_2041_1_933 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_2041_1_545 e) (ec99905_2041_1_589 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec99905_2041_1_589 e) (ec99905_2041_1_545 e) (ec99905_2041_1_566 e)

private theorem ec99905_2041_1_937 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_930 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_930 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_930 e)

private theorem ec99905_2041_1_938 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_930 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_930 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_930 e)

private theorem ec99905_2041_1_952 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 151257188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 151257188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 151257188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_125 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e)

private theorem ec99905_2041_1_954 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 151257188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 151257188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 151257188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_125 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e)

private theorem ec99905_2041_1_955 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e)

private theorem ec99905_2041_1_956 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_113 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e)

private theorem ec99905_2041_1_957 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e) ec99905_2041_1_113 (ec99905_2041_1_925 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e)

private theorem ec99905_2041_1_958 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 151257188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 151257188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 151257188) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e)

private theorem ec99905_2041_1_959 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e) ec99905_2041_1_125 (ec99905_2041_1_926 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e)

private theorem ec99905_2041_1_960 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_113 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e)

private theorem ec99905_2041_1_964 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_962 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_962 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_962 e)

private theorem ec99905_2041_1_965 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_962 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_962 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_962 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_962 e)

private theorem ec99905_2041_1_966 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_962 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_962 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_962 e)

private theorem ec99905_2041_1_968 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_961 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_961 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_961 e)

private theorem ec99905_2041_1_970 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_962 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_962 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_962 e)

private theorem ec99905_2041_1_972 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22432) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22432) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e)

private theorem ec99905_2041_1_974 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22432) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22432) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_227 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e)

private theorem ec99905_2041_1_975 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22432) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22432) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22432) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_227 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e)

private theorem ec99905_2041_1_976 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e) ec99905_2041_1_227 (ec99905_2041_1_923 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e)

private theorem ec99905_2041_1_979 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_971 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_971 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_971 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_971 e)

private theorem ec99905_2041_1_982 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_971 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_971 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_971 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_971 e)

private theorem ec99905_2041_1_984 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_971 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_971 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_971 e)

private theorem ec99905_2041_1_985 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_971 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_971 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_971 e)

private theorem ec99905_2041_1_986 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_971 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_971 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_971 e)

private theorem ec99905_2041_1_987 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e) ec99905_2041_1_6 ec99905_2041_1_304 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e) ec99905_2041_1_6 (ec99905_2041_1_138 e) ec99905_2041_1_304 (ec99905_2041_1_629 e)

private theorem ec99905_2041_1_1002 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_220 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e)

private theorem ec99905_2041_1_1003 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e)

private theorem ec99905_2041_1_1005 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e) ec99905_2041_1_220 (ec99905_2041_1_942 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e)

private theorem ec99905_2041_1_1008 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_220 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e)

private theorem ec99905_2041_1_1013 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1009 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1009 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1009 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_1009 e)

private theorem ec99905_2041_1_1016 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1009 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1009 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_1009 e)

private theorem ec99905_2041_1_1017 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1009 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1009 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_1009 e)

private theorem ec99905_2041_1_1019 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1009 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1009 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_1009 e)

private theorem ec99905_2041_1_1040 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_961 e) ec99905_2041_1_88 ec99905_2041_1_237 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_961 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2041_1_88) (Nat.mul n ec99905_2041_1_237) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_961 e) ec99905_2041_1_88 ec99905_2041_1_237

private theorem ec99905_2041_1_1041 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_962 e) ec99905_2041_1_88 ec99905_2041_1_235 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_962 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2041_1_88) (Nat.mul n ec99905_2041_1_235) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_964 e ec99905_2041_1_88 ec99905_2041_1_235

private theorem ec99905_2041_1_1042 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_223 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)

private theorem ec99905_2041_1_1044 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_223 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)

private theorem ec99905_2041_1_1045 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)

private theorem ec99905_2041_1_1050 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) ec99905_2041_1_223 (ec99905_2041_1_996 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)

private theorem ec99905_2041_1_1051 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_1043 e)

private theorem ec99905_2041_1_1052 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_1043 e)

private theorem ec99905_2041_1_1053 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_1043 e)

private theorem ec99905_2041_1_1055 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_2041_1_1043 e)

private theorem ec99905_2041_1_1056 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_1043 e)

private theorem ec99905_2041_1_1058 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_1043 e)

private theorem ec99905_2041_1_1068 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_1038 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_1038 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_179 (ec99905_2041_1_1038 e)

private theorem ec99905_2041_1_1071 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_1038 e) ec99905_2041_1_124 (ec99905_2041_1_1038 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_184 (ec99905_2041_1_1038 e)

private theorem ec99905_2041_1_1072 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_1038 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_1038 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_204 (ec99905_2041_1_1038 e)

private theorem ec99905_2041_1_1073 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_1038 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462088) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_1038 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_236 (ec99905_2041_1_1038 e)

private theorem ec99905_2041_1_1074 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1069 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1069 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_1069 e)

private theorem ec99905_2041_1_1075 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1069 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1069 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_1069 e)

private theorem ec99905_2041_1_1078 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e) ec99905_2041_1_183 (ec99905_2041_1_1046 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e)

private theorem ec99905_2041_1_1080 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_183 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e)

private theorem ec99905_2041_1_1081 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078188) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e)

private theorem ec99905_2041_1_1084 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_183 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e)

private theorem ec99905_2041_1_1086 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_1083 e)

private theorem ec99905_2041_1_1087 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1083 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1083 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_1083 e)

private theorem ec99905_2041_1_1088 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_1083 e)

private theorem ec99905_2041_1_1089 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1083 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1083 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_1083 e)

private theorem ec99905_2041_1_1090 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1083 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1083 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_1083 e)

private theorem ec99905_2041_1_1108 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_608 e).1 ((ec99905_2041_1_458 e).1 (ec99905_2041_1_883 e ec_h0)) (ec99905_2041_1_460 e ec_h0)

private theorem ec99905_2041_1_1109 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703 ec99905_2041_1_38 ec99905_2041_1_271 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703 ec99905_2041_1_38 ec99905_2041_1_530 ec99905_2041_1_271 ec99905_2041_1_763

private theorem ec99905_2041_1_1111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_217 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e)

private theorem ec99905_2041_1_1112 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_217 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e)

private theorem ec99905_2041_1_1114 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e)) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_67 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_627 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26210205700)) (ec99905_2041_1_987 e)

private theorem ec99905_2041_1_1115 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18446744073709591462188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18446744073709591462188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18446744073709591462188) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e)

private theorem ec99905_2041_1_1116 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e) ec99905_2041_1_217 (ec99905_2041_1_1097 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e)

private theorem ec99905_2041_1_1117 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1113 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1113 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_1113 e)

private theorem ec99905_2041_1_1118 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1113 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1113 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_1113 e)

private theorem ec99905_2041_1_1119 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1113 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1113 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_1113 e)

private theorem ec99905_2041_1_1120 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_1113 e)

private theorem ec99905_2041_1_1121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_1113 e)

private theorem ec99905_2041_1_1126 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1083 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2041_1_88) ec99905_2041_1_316 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1083 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2041_1_88)) (Nat.mul n ec99905_2041_1_316) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1090 e ec99905_2041_1_88 ec99905_2041_1_316

private theorem ec99905_2041_1_1134 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_684 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_2041_1_684 e) (ec99905_2041_1_13 e) (@OAI.NumberTheory.Transcendence.Mobile.Config.Valid.ell_ge (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.valid e)) ((ec99905_2041_1_588 e).1 (ec99905_2041_1_883 e ec_h0))

private theorem ec99905_2041_1_1143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1113 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2041_1_88) ec99905_2041_1_318 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1113 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2041_1_88)) (Nat.mul n ec99905_2041_1_318) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1117 e ec99905_2041_1_88 ec99905_2041_1_318

private theorem ec99905_2041_1_1156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_621 e).2.2.2.2.2.2.1 (ec99905_2041_1_1108 e ec_h0)

private theorem ec99905_2041_1_1161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_521 e) (ec99905_2041_1_138 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_2041_1_521 e) (ec99905_2041_1_138 e) (ec99905_2041_1_521 e) (ec99905_2041_1_233 e ec99905_2041_1_88 (ec99905_2041_1_521 e) ec99905_2041_1_88 (ec99905_2041_1_521 e) (ec99905_2041_1_242 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec99905_2041_1_88) (ec99905_2041_1_531 e)) (ec99905_2041_1_242 e)

private theorem ec99905_2041_1_1167 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_835 e) ec99905_2041_1_54 (ec99905_2041_1_557 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_897 e ec99905_2041_1_54 (ec99905_2041_1_548 e) (ec99905_2041_1_557 e) (ec99905_2041_1_894 e)

private theorem ec99905_2041_1_1176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) ec99905_2041_1_47 (ec99905_2041_1_747 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_909 e ec99905_2041_1_47 (ec99905_2041_1_165 e) (ec99905_2041_1_747 e) (ec99905_2041_1_913 e)

private theorem ec99905_2041_1_1178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_849 e) ec99905_2041_1_54 (ec99905_2041_1_557 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_904 e ec99905_2041_1_54 (ec99905_2041_1_576 e) (ec99905_2041_1_557 e) (ec99905_2041_1_902 e)

private theorem ec99905_2041_1_1182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_128 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e)

private theorem ec99905_2041_1_1183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) ec99905_2041_1_128 (ec99905_2041_1_1180 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e)

private theorem ec99905_2041_1_1184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078088) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e)

private theorem ec99905_2041_1_1185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_128 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e)

private theorem ec99905_2041_1_1186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1181 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1181 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_1181 e)

private theorem ec99905_2041_1_1187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1181 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1181 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_1181 e)

private theorem ec99905_2041_1_1188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1181 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1181 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1181 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_1181 e)

private theorem ec99905_2041_1_1191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_910 e) ec99905_2041_1_59 (ec99905_2041_1_831 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_932 e ec99905_2041_1_59 (ec99905_2041_1_63 e) (ec99905_2041_1_831 e) (ec99905_2041_1_929 e)

private theorem ec99905_2041_1_1200 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e) ec99905_2041_1_61 (ec99905_2041_1_750 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_958 e ec99905_2041_1_61 (ec99905_2041_1_534 e) (ec99905_2041_1_750 e) (ec99905_2041_1_959 e)

private theorem ec99905_2041_1_1201 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e) ec99905_2041_1_55 (ec99905_2041_1_730 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_955 e ec99905_2041_1_55 (ec99905_2041_1_583 e) (ec99905_2041_1_730 e) (ec99905_2041_1_957 e)

private theorem ec99905_2041_1_1203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e) ec99905_2041_1_122 (ec99905_2041_1_745 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_972 e ec99905_2041_1_122 ec99905_2041_1_530 (ec99905_2041_1_745 e) (ec99905_2041_1_976 e)

private theorem ec99905_2041_1_1221 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e) ec99905_2041_1_116 (ec99905_2041_1_873 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1003 e ec99905_2041_1_116 (ec99905_2041_1_248 e) (ec99905_2041_1_873 e) (ec99905_2041_1_1005 e)

private theorem ec99905_2041_1_1234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_835 e) ec99905_2041_1_32 ec99905_2041_1_290 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_897 e ec99905_2041_1_32 (ec99905_2041_1_138 e) ec99905_2041_1_290 (ec99905_2041_1_1167 e)

private theorem ec99905_2041_1_1237 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064684) ec99905_2041_1_130 (ec99905_2041_1_849 e) ec99905_2041_1_32 ec99905_2041_1_290 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_904 e ec99905_2041_1_32 (ec99905_2041_1_138 e) ec99905_2041_1_290 (ec99905_2041_1_1178 e)

private theorem ec99905_2041_1_1240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) ec99905_2041_1_107 ec99905_2041_1_824 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1045 e ec99905_2041_1_107 (ec99905_2041_1_583 e) ec99905_2041_1_824 (ec99905_2041_1_1050 e)

private theorem ec99905_2041_1_1243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) ec99905_2041_1_26 ec99905_2041_1_317 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_909 e ec99905_2041_1_26 (ec99905_2041_1_583 e) ec99905_2041_1_317 (ec99905_2041_1_1176 e)

private theorem ec99905_2041_1_1254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_548 e) (ec99905_2041_1_263 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_198 e ec99905_2041_1_155 ec99905_2041_1_166 (ec99905_2041_1_548 e) (ec99905_2041_1_263 e) (ec99905_2041_1_550 e) (ec99905_2041_1_182 e (nat_lit 10) ec99905_2041_1_88 (ec99905_2041_1_138 e) (ec99905_2041_1_1161 e)) ec99905_2041_1_554

private theorem ec99905_2041_1_1255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_138 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_545 e) (ec99905_2041_1_589 e) (ec99905_2041_1_920 e ec_h0) (ec99905_2041_1_933 e)) (ec99905_2041_1_882 e ec_h0)

private theorem ec99905_2041_1_1256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_1038 e) ec99905_2041_1_59 (ec99905_2041_1_831 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1073 e ec99905_2041_1_59 (ec99905_2041_1_692 e) (ec99905_2041_1_831 e) (ec99905_2041_1_1071 e)

private theorem ec99905_2041_1_1262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e) ec99905_2041_1_126 (ec99905_2041_1_980 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1081 e ec99905_2041_1_126 (ec99905_2041_1_63 e) (ec99905_2041_1_980 e) (ec99905_2041_1_1078 e)

private theorem ec99905_2041_1_1264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_910 e) ec99905_2041_1_16 ec99905_2041_1_293 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_932 e ec99905_2041_1_16 (ec99905_2041_1_705 e) ec99905_2041_1_293 (ec99905_2041_1_1191 e)

private theorem ec99905_2041_1_1265 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e) ec99905_2041_1_11 ec99905_2041_1_302 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_955 e ec99905_2041_1_11 (ec99905_2041_1_545 e) ec99905_2041_1_302 (ec99905_2041_1_1201 e)

private theorem ec99905_2041_1_1267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e) ec99905_2041_1_8 ec99905_2041_1_294 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_958 e ec99905_2041_1_8 (ec99905_2041_1_569 e) ec99905_2041_1_294 (ec99905_2041_1_1200 e)

private theorem ec99905_2041_1_1269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e) ec99905_2041_1_78 ec99905_2041_1_558 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_972 e ec99905_2041_1_78 (ec99905_2041_1_248 e) ec99905_2041_1_558 (ec99905_2041_1_1203 e)

private theorem ec99905_2041_1_1270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e) ec99905_2041_1_127 (ec99905_2041_1_967 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1115 e ec99905_2041_1_127 (ec99905_2041_1_548 e) (ec99905_2041_1_967 e) (ec99905_2041_1_1116 e)

private theorem ec99905_2041_1_1274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e) ec99905_2041_1_72 (ec99905_2041_1_746 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1003 e ec99905_2041_1_72 (ec99905_2041_1_258 e) (ec99905_2041_1_746 e) (ec99905_2041_1_1221 e)

private theorem ec99905_2041_1_1278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) ec99905_2041_1_60 ec99905_2041_1_555 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1045 e ec99905_2041_1_60 ec99905_2041_1_530 ec99905_2041_1_555 (ec99905_2041_1_1240 e)

private theorem ec99905_2041_1_1280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e)) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_113 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_960 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148)) (ec99905_2041_1_1265 e)

private theorem ec99905_2041_1_1281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e)) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_125 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_952 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 151257188)) (ec99905_2041_1_1267 e)

private theorem ec99905_2041_1_1284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462088) ec99905_2041_1_124 (ec99905_2041_1_1038 e) ec99905_2041_1_16 ec99905_2041_1_293 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1073 e ec99905_2041_1_16 (ec99905_2041_1_705 e) ec99905_2041_1_293 (ec99905_2041_1_1256 e)

private theorem ec99905_2041_1_1285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e) ec99905_2041_1_19 ec99905_2041_1_320 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_972 e ec99905_2041_1_19 ec99905_2041_1_139 ec99905_2041_1_320 (ec99905_2041_1_1269 e)

private theorem ec99905_2041_1_1292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e) ec99905_2041_1_71 (ec99905_2041_1_810 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1081 e ec99905_2041_1_71 (ec99905_2041_1_576 e) (ec99905_2041_1_810 e) (ec99905_2041_1_1262 e)

private theorem ec99905_2041_1_1296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e) ec99905_2041_1_37 ec99905_2041_1_313 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1003 e ec99905_2041_1_37 (ec99905_2041_1_569 e) ec99905_2041_1_313 (ec99905_2041_1_1274 e)

private theorem ec99905_2041_1_1299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) ec99905_2041_1_39 ec99905_2041_1_330 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1045 e ec99905_2041_1_39 ec99905_2041_1_139 ec99905_2041_1_330 (ec99905_2041_1_1278 e)

private theorem ec99905_2041_1_1300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e) ec99905_2041_1_69 (ec99905_2041_1_811 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1115 e ec99905_2041_1_69 (ec99905_2041_1_534 e) (ec99905_2041_1_811 e) (ec99905_2041_1_1270 e)

private theorem ec99905_2041_1_1305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) ec99905_2041_1_58 (ec99905_2041_1_1150 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1184 e ec99905_2041_1_58 (ec99905_2041_1_690 e) (ec99905_2041_1_1150 e) (ec99905_2041_1_1183 e)

private theorem ec99905_2041_1_1309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_433 e (ec99905_2041_1_517 e)) (ec99905_2041_1_692 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_2041_1_433 e (ec99905_2041_1_517 e)) (ec99905_2041_1_692 e) (ec99905_2041_1_788 e) (ec99905_2041_1_233 e (ec99905_2041_1_517 e) (ec99905_2041_1_521 e) (ec99905_2041_1_655 e) (ec99905_2041_1_788 e) (ec99905_2041_1_242 e) (ec99905_2041_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_2041_1_517 e) (ec99905_2041_1_521 e) ec99905_2041_1_88 (ec99905_2041_1_521 e) (ec99905_2041_1_531 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_2041_1_517 e) (ec99905_2041_1_138 e) (ec99905_2041_1_655 e) (ec99905_2041_1_521 e) (ec99905_2041_1_788 e) (ec99905_2041_1_523 e) (ec99905_2041_1_242 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_2041_1_517 e) ec99905_2041_1_88 (ec99905_2041_1_521 e) (ec99905_2041_1_521 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_2041_1_521 e))))

private theorem ec99905_2041_1_1311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_223 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1044 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_2041_1_1299 e)

private theorem ec99905_2041_1_1327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e) ec99905_2041_1_27 ec99905_2041_1_297 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1081 e ec99905_2041_1_27 (ec99905_2041_1_690 e) ec99905_2041_1_297 (ec99905_2041_1_1292 e)

private theorem ec99905_2041_1_1336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e) ec99905_2041_1_28 ec99905_2041_1_312 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1115 e ec99905_2041_1_28 (ec99905_2041_1_692 e) ec99905_2041_1_312 (ec99905_2041_1_1300 e)

private theorem ec99905_2041_1_1340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2041_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_183 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1080 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36893488147419143078188)) (ec99905_2041_1_1327 e)

private theorem ec99905_2041_1_1360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2041_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_217 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1111 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709591462188)) (ec99905_2041_1_1336 e)

private theorem ec99905_2041_1_1361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_692 e) (ec99905_2041_1_784 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_198 e (ec99905_2041_1_517 e) (ec99905_2041_1_463 e) (ec99905_2041_1_692 e) (ec99905_2041_1_784 e) (ec99905_2041_1_1309 e) (ec99905_2041_1_490 e ec99905_2041_1_155 (ec99905_2041_1_534 e) (ec99905_2041_1_548 e) (ec99905_2041_1_563 e) (ec99905_2041_1_550 e)) (ec99905_2041_1_339 e)

private theorem ec99905_2041_1_1378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) ec99905_2041_1_15 ec99905_2041_1_292 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1184 e ec99905_2041_1_15 (ec99905_2041_1_1133 e) ec99905_2041_1_292 (ec99905_2041_1_1305 e)

private theorem ec99905_2041_1_1380 :
    @LT.lt Real Real.instLT ec99905_2041_1_535 ec99905_2041_1_149 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703 (Nat.add ec99905_2041_1_348 ec99905_2041_1_244) ec99905_2041_1_535 ec99905_2041_1_149 (Nat.mul (nat_lit 10) ec99905_2041_1_201) (Nat.mul (nat_lit 7) ec99905_2041_1_121) (ec99905_2041_1_771 ec99905_2041_1_530 ec99905_2041_1_201 (nat_lit 10) (ec99905_2041_1_761 ec99905_2041_1_38 ec99905_2041_1_530 ec99905_2041_1_271 ec99905_2041_1_763)) (ec99905_2041_1_768 ec99905_2041_1_88 ec99905_2041_1_121 (nat_lit 7) (ec99905_2041_1_764 (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_2041_1_1109)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_2041_1_765 ec99905_2041_1_538 ec99905_2041_1_170 ec99905_2041_1_348 ec99905_2041_1_244 (ec99905_2041_1_768 ec99905_2041_1_530 ec99905_2041_1_208 (nat_lit 100) (ec99905_2041_1_764 ec99905_2041_1_38 ec99905_2041_1_530 ec99905_2041_1_271 ec99905_2041_1_763)) (ec99905_2041_1_771 ec99905_2041_1_88 ec99905_2041_1_114 (nat_lit 70) (ec99905_2041_1_761 (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_2041_1_1109)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)

private theorem ec99905_2041_1_1391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_2041_1_169 (ec99905_2041_1_583 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) (Nat.add ec99905_2041_1_604 ec99905_2041_1_596) ec99905_2041_1_169 (ec99905_2041_1_583 e) (Nat.mul (nat_lit 100000) ec99905_2041_1_207) (ec99905_2041_1_147 ec99905_2041_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_905 e) ec99905_2041_1_88 ec99905_2041_1_207 (nat_lit 100000) (ec99905_2041_1_912 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_2041_1_1243 e))) (ec99905_2041_1_908 e ec99905_2041_1_26 (ec99905_2041_1_583 e) ec99905_2041_1_317 (ec99905_2041_1_1176 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_905 e) ec99905_2041_1_604 ec99905_2041_1_596 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_905 e) ec99905_2041_1_573 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_2041_1_905 e) ec99905_2041_1_167 (ec99905_2041_1_165 e) ec99905_2041_1_323 ec99905_2041_1_394 (ec99905_2041_1_915 e ec99905_2041_1_88 ec99905_2041_1_240 (nat_lit 100) (ec99905_2041_1_908 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_2041_1_1243 e))) (ec99905_2041_1_912 e ec99905_2041_1_47 (ec99905_2041_1_165 e) (ec99905_2041_1_747 e) (ec99905_2041_1_913 e)) (ec99905_2041_1_228 ec99905_2041_1_532 (ec99905_2041_1_165 e) (ec99905_2041_1_228 ec99905_2041_1_504 ec99905_2041_1_532 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_2041_1_504 ec99905_2041_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_2041_1_504 ec99905_2041_1_88 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_2041_1_532 ec99905_2041_1_504 ec99905_2041_1_518.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_2041_1_514 (ec99905_2041_1_84 e) (ec99905_2041_1_41 e ec_h0) ec99905_2041_1_520)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_2041_1_905 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_2041_1_165 e)) (ec99905_2041_1_583 e) ec99905_2041_1_447 ec99905_2041_1_347 (ec99905_2041_1_915 e (ec99905_2041_1_165 e) ec99905_2041_1_378 (nat_lit 1000) (ec99905_2041_1_908 e ec99905_2041_1_47 (ec99905_2041_1_165 e) (ec99905_2041_1_747 e) (ec99905_2041_1_913 e))) (ec99905_2041_1_912 e ec99905_2041_1_26 (ec99905_2041_1_583 e) ec99905_2041_1_317 (ec99905_2041_1_1176 e)) (ec99905_2041_1_459 e).2.1))

private theorem ec99905_2041_1_1421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_971 e) (Nat.add ec99905_2041_1_700 ec99905_2041_1_822) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_982 e ec99905_2041_1_700 ec99905_2041_1_822 Bool.true Bool.true (ec99905_2041_1_985 e ec99905_2041_1_661 Bool.true (nat_lit 31) (ec99905_2041_1_979 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec99905_2041_1_88) ec99905_2041_1_538 ec99905_2041_1_384 ec99905_2041_1_510 (ec99905_2041_1_984 e ec99905_2041_1_88 ec99905_2041_1_335 (nat_lit 69) (ec99905_2041_1_974 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22432)) (ec99905_2041_1_1285 e))) (ec99905_2041_1_986 e ec99905_2041_1_530 ec99905_2041_1_478 (nat_lit 100) (ec99905_2041_1_975 e ec99905_2041_1_122 ec99905_2041_1_530 (ec99905_2041_1_745 e) (ec99905_2041_1_976 e))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1)) (ec99905_2041_1_985 e ec99905_2041_1_804 Bool.true (nat_lit 99) (ec99905_2041_1_979 e (ec99905_2041_1_181 ec99905_2041_1_539) (ec99905_2041_1_248 e) ec99905_2041_1_667 ec99905_2041_1_430 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_2041_1_971 e) ec99905_2041_1_139 ec99905_2041_1_539 ec99905_2041_1_395 ec99905_2041_1_501 (ec99905_2041_1_974 e ec99905_2041_1_19 ec99905_2041_1_139 ec99905_2041_1_320 (ec99905_2041_1_1269 e)) (ec99905_2041_1_984 e ec99905_2041_1_530 ec99905_2041_1_470 (nat_lit 32) (ec99905_2041_1_974 e ec99905_2041_1_122 ec99905_2041_1_530 (ec99905_2041_1_745 e) (ec99905_2041_1_976 e)))) (ec99905_2041_1_975 e ec99905_2041_1_78 (ec99905_2041_1_248 e) ec99905_2041_1_558 (ec99905_2041_1_1203 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 32) (nat_lit 0) ec99905_2041_1_88 (ec99905_2041_1_138 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 26210205700) ec99905_2041_1_67 (ec99905_2041_1_551 e) (Nat.add ec99905_2041_1_508 ec99905_2041_1_356) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4294967296) ec99905_2041_1_88) (ec99905_2041_1_138 e) (Nat.mul (nat_lit 4294967296) ec99905_2041_1_103) (ec99905_2041_1_83 ec99905_2041_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_635 e) ec99905_2041_1_88 ec99905_2041_1_103 (nat_lit 4294967296) (ec99905_2041_1_1114 e)) (ec99905_2041_1_631 e ec99905_2041_1_6 (ec99905_2041_1_138 e) ec99905_2041_1_304 (ec99905_2041_1_629 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_635 e) ec99905_2041_1_508 ec99905_2041_1_356 Bool.true Bool.true (ec99905_2041_1_639 e ec99905_2041_1_163 (ec99905_2041_1_138 e) ec99905_2041_1_222 ec99905_2041_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_635 e) ec99905_2041_1_88 ec99905_2041_1_104 (nat_lit 6552551424) (ec99905_2041_1_631 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26210205700)) (ec99905_2041_1_987 e))) (ec99905_2041_1_627 e ec99905_2041_1_6 (ec99905_2041_1_138 e) ec99905_2041_1_304 (ec99905_2041_1_629 e)) (ec99905_2041_1_209 (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) (ec99905_2041_1_209 (ec99905_2041_1_545 e) (ec99905_2041_1_589 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 26214662148) ec99905_2041_1_113 (ec99905_2041_1_925 e) (Nat.add ec99905_2041_1_612 ec99905_2041_1_729) ec99905_2041_1_163 (ec99905_2041_1_545 e) (Nat.mul (nat_lit 6552551424) ec99905_2041_1_237) (ec99905_2041_1_172 ec99905_2041_1_11) (ec99905_2041_1_1040 e (nat_lit 6552551424) (ec99905_2041_1_1280 e)) (ec99905_2041_1_956 e ec99905_2041_1_11 (ec99905_2041_1_545 e) ec99905_2041_1_302 (ec99905_2041_1_1201 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_961 e) ec99905_2041_1_612 ec99905_2041_1_729 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_961 e) ec99905_2041_1_584 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_2041_1_961 e) ec99905_2041_1_169 (ec99905_2041_1_583 e) ec99905_2041_1_295 ec99905_2041_1_402 (ec99905_2041_1_968 e ec99905_2041_1_88 ec99905_2041_1_238 (nat_lit 100000) (ec99905_2041_1_956 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148)) (ec99905_2041_1_1265 e))) (ec99905_2041_1_960 e ec99905_2041_1_55 (ec99905_2041_1_583 e) (ec99905_2041_1_730 e) (ec99905_2041_1_957 e)) (ec99905_2041_1_1391 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_961 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_2041_1_583 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_545 e) ec99905_2041_1_161) ec99905_2041_1_454 ec99905_2041_1_536 (ec99905_2041_1_968 e (ec99905_2041_1_583 e) ec99905_2041_1_383 (nat_lit 65536) (ec99905_2041_1_956 e ec99905_2041_1_55 (ec99905_2041_1_583 e) (ec99905_2041_1_730 e) (ec99905_2041_1_957 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_2041_1_961 e) (ec99905_2041_1_545 e) ec99905_2041_1_161 ec99905_2041_1_307 ec99905_2041_1_282 (ec99905_2041_1_960 e ec99905_2041_1_11 (ec99905_2041_1_545 e) ec99905_2041_1_302 (ec99905_2041_1_1201 e)) (ec99905_2041_1_1040 e (nat_lit 1048576) (ec99905_2041_1_1280 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_2041_1_545 e)).2.1 (ec99905_2041_1_423 e))))) (ec99905_2041_1_933 e)) (ec99905_2041_1_882 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_635 e) ec99905_2041_1_224 Bool.true (nat_lit 2257584127) (ec99905_2041_1_639 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 (nat_lit 0) ec99905_2041_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_2041_1_635 e)) (ec99905_2041_1_1114 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))))))

private theorem ec99905_2041_1_1425 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_643 (ec99905_2041_1_583 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) (Nat.add ec99905_2041_1_826 ec99905_2041_1_814) ec99905_2041_1_643 (ec99905_2041_1_583 e) (Nat.add ec99905_2041_1_417 ec99905_2041_1_492) (ec99905_2041_1_257 ec99905_2041_1_107) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_2041_1_1043 e) ec99905_2041_1_139 ec99905_2041_1_544 ec99905_2041_1_417 ec99905_2041_1_492 (ec99905_2041_1_1044 e ec99905_2041_1_39 ec99905_2041_1_139 ec99905_2041_1_330 (ec99905_2041_1_1278 e)) (ec99905_2041_1_1053 e ec99905_2041_1_530 ec99905_2041_1_446 (nat_lit 64) (ec99905_2041_1_1044 e ec99905_2041_1_60 ec99905_2041_1_530 ec99905_2041_1_555 (ec99905_2041_1_1240 e)))) (ec99905_2041_1_1042 e ec99905_2041_1_107 (ec99905_2041_1_583 e) ec99905_2041_1_824 (ec99905_2041_1_1050 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_2041_1_1052 e ec99905_2041_1_826 ec99905_2041_1_814 Bool.true Bool.true (ec99905_2041_1_1052 e ec99905_2041_1_497 ec99905_2041_1_672 Bool.false Bool.true (ec99905_2041_1_1051 e ec99905_2041_1_443 Bool.false (nat_lit 9) (ec99905_2041_1_1055 e ec99905_2041_1_139 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_393 (nat_lit 0) (ec99905_2041_1_1042 e ec99905_2041_1_39 ec99905_2041_1_139 ec99905_2041_1_330 (ec99905_2041_1_1278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_2041_1_1043 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec99905_2041_1_139 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec99905_2041_1_1051 e ec99905_2041_1_633 Bool.true (nat_lit 63) (ec99905_2041_1_1058 e ec99905_2041_1_535 ec99905_2041_1_149 ec99905_2041_1_477 ec99905_2041_1_414 (ec99905_2041_1_1056 e ec99905_2041_1_530 ec99905_2041_1_426 (nat_lit 10) (ec99905_2041_1_1042 e ec99905_2041_1_60 ec99905_2041_1_530 ec99905_2041_1_555 (ec99905_2041_1_1240 e))) (ec99905_2041_1_1053 e ec99905_2041_1_88 ec99905_2041_1_289 (nat_lit 7) (ec99905_2041_1_1311 e)) ec99905_2041_1_1380))) (ec99905_2041_1_1052 e ec99905_2041_1_673 ec99905_2041_1_455 Bool.false Bool.true (ec99905_2041_1_1051 e ec99905_2041_1_630 Bool.false (nat_lit 9) (ec99905_2041_1_1055 e ec99905_2041_1_169 (ec99905_2041_1_583 e) ec99905_2041_1_386 ec99905_2041_1_480 (ec99905_2041_1_1056 e ec99905_2041_1_88 ec99905_2041_1_301 (nat_lit 100000) (ec99905_2041_1_1042 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_2041_1_1299 e))) (ec99905_2041_1_1044 e ec99905_2041_1_107 (ec99905_2041_1_583 e) ec99905_2041_1_824 (ec99905_2041_1_1050 e)) (ec99905_2041_1_1391 e ec_h0))) (ec99905_2041_1_1051 e ec99905_2041_1_422 Bool.true (nat_lit 999551) (ec99905_2041_1_1058 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 (nat_lit 0) ec99905_2041_1_289 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_2041_1_1043 e)) (ec99905_2041_1_1311 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec99905_2041_1_1429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_2041_1_545 e) ec99905_2041_1_156 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_2041_1_545 e) ec99905_2041_1_156) (ec99905_2041_1_583 e) ec99905_2041_1_643 (ec99905_2041_1_76 (nat_lit 64) (ec99905_2041_1_545 e) ec99905_2041_1_88 (ec99905_2041_1_920 e ec_h0)) (ec99905_2041_1_1425 e ec_h0)

private theorem ec99905_2041_1_1430 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_545 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_2041_1_545 e) ec99905_2041_1_156 (ec99905_2041_1_1429 e ec_h0)

private theorem ec99905_2041_1_1431 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec99905_2041_1_545 e) (ec99905_2041_1_589 e) → @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_589 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_200 (ec99905_2041_1_545 e) (ec99905_2041_1_589 e) (ec99905_2041_1_1430 e ec_h0)

private theorem ec99905_2041_1_1432 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_589 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1431 e ec_h0 (ec99905_2041_1_933 e)

private theorem ec99905_2041_1_1434 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) → @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_138 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_200 (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) (ec99905_2041_1_1432 e ec_h0)

private theorem ec99905_2041_1_1435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_138 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1434 e ec_h0 (ec99905_2041_1_882 e ec_h0)

private theorem ec99905_2041_1_1449 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_971 e) (Nat.add ec99905_2041_1_496 ec99905_2041_1_1010) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_982 e ec99905_2041_1_496 ec99905_2041_1_1010 Bool.false Bool.true (ec99905_2041_1_985 e ec99905_2041_1_442 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_2041_1_971 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_139 (nat_lit 0) ec99905_2041_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_2041_1_971 e)) (ec99905_2041_1_975 e ec99905_2041_1_19 ec99905_2041_1_139 ec99905_2041_1_320 (ec99905_2041_1_1269 e)) ec99905_2041_1_352)) (ec99905_2041_1_1421 e ec_h0)

private theorem ec99905_2041_1_1451 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_896 e) (Nat.add ec99905_2041_1_285 ec99905_2041_1_324) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_896 e) ec99905_2041_1_156 (ec99905_2041_1_138 e) ec99905_2041_1_285 ec99905_2041_1_324 (ec99905_2041_1_901 e ec99905_2041_1_88 ec99905_2041_1_185 (nat_lit 18446744073709551616) (ec99905_2041_1_899 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064684)) (ec99905_2041_1_1234 e))) (ec99905_2041_1_893 e ec99905_2041_1_32 (ec99905_2041_1_138 e) ec99905_2041_1_290 (ec99905_2041_1_1167 e)) (ec99905_2041_1_1435 e ec_h0)

private theorem ec99905_2041_1_1452 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_906 e) (Nat.add ec99905_2041_1_285 ec99905_2041_1_324) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_906 e) ec99905_2041_1_156 (ec99905_2041_1_138 e) ec99905_2041_1_285 ec99905_2041_1_324 (ec99905_2041_1_914 e ec99905_2041_1_88 ec99905_2041_1_185 (nat_lit 18446744073709551616) (ec99905_2041_1_911 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064684)) (ec99905_2041_1_1237 e))) (ec99905_2041_1_903 e ec99905_2041_1_32 (ec99905_2041_1_138 e) ec99905_2041_1_290 (ec99905_2041_1_1178 e)) (ec99905_2041_1_1435 e ec_h0)

private theorem ec99905_2041_1_1453 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_896 e) (Nat.mul (Nat.succ (nat_lit 9)) ec99905_2041_1_533) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_896 e) ec99905_2041_1_533 Bool.true (nat_lit 9) (ec99905_2041_1_1451 e ec_h0)

private theorem ec99905_2041_1_1454 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_906 e) (Nat.mul (Nat.succ (nat_lit 9)) ec99905_2041_1_533) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_906 e) ec99905_2041_1_533 Bool.true (nat_lit 9) (ec99905_2041_1_1452 e ec_h0)

private theorem ec99905_2041_1_1455 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_896 e) ec99905_2041_1_593 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_896 e) (Nat.add ec99905_2041_1_590 ec99905_2041_1_593) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_896 e) ec99905_2041_1_590 ec99905_2041_1_593 Bool.true Bool.false (ec99905_2041_1_1453 e ec_h0)

private theorem ec99905_2041_1_1456 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_906 e) ec99905_2041_1_593 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_906 e) (Nat.add ec99905_2041_1_590 ec99905_2041_1_593) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_906 e) ec99905_2041_1_590 ec99905_2041_1_593 Bool.true Bool.false (ec99905_2041_1_1454 e ec_h0)

private theorem ec99905_2041_1_1473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_906 e) (Nat.add ec99905_2041_1_590 ec99905_2041_1_593) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1456 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_2041_1_906 e) (ec99905_2041_1_263 e) (ec99905_2041_1_576 e) ec99905_2041_1_368 ec99905_2041_1_359 (ec99905_2041_1_914 e (ec99905_2041_1_138 e) ec99905_2041_1_283 (nat_lit 10) (ec99905_2041_1_911 e ec99905_2041_1_32 (ec99905_2041_1_138 e) ec99905_2041_1_290 (ec99905_2041_1_1178 e))) (ec99905_2041_1_903 e ec99905_2041_1_54 (ec99905_2041_1_576 e) (ec99905_2041_1_557 e) (ec99905_2041_1_902 e)) (ec99905_2041_1_493 e))

private theorem ec99905_2041_1_1474 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_160 (ec99905_2041_1_351 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 22432) ec99905_2041_1_227 (ec99905_2041_1_923 e) (Nat.add ec99905_2041_1_496 ec99905_2041_1_1010) ec99905_2041_1_160 (ec99905_2041_1_351 e) (Nat.mul (nat_lit 552) ec99905_2041_1_331) (Nat.mul (nat_lit 25) ec99905_2041_1_444) (ec99905_2041_1_986 e ec99905_2041_1_88 ec99905_2041_1_331 (nat_lit 552) (ec99905_2041_1_975 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22432)) (ec99905_2041_1_1285 e))) (ec99905_2041_1_984 e (ec99905_2041_1_248 e) ec99905_2041_1_444 (nat_lit 25) (ec99905_2041_1_974 e ec99905_2041_1_78 (ec99905_2041_1_248 e) ec99905_2041_1_558 (ec99905_2041_1_1203 e))) (nat_lit 3) ((by decide +kernel)) (ec99905_2041_1_1449 e ec_h0)

private theorem ec99905_2041_1_1480 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_896 e) (Nat.add ec99905_2041_1_590 ec99905_2041_1_593) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1455 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_2041_1_896 e) (ec99905_2041_1_263 e) (ec99905_2041_1_548 e) ec99905_2041_1_368 ec99905_2041_1_359 (ec99905_2041_1_901 e (ec99905_2041_1_138 e) ec99905_2041_1_283 (nat_lit 10) (ec99905_2041_1_899 e ec99905_2041_1_32 (ec99905_2041_1_138 e) ec99905_2041_1_290 (ec99905_2041_1_1167 e))) (ec99905_2041_1_893 e ec99905_2041_1_54 (ec99905_2041_1_548 e) (ec99905_2041_1_557 e) (ec99905_2041_1_894 e)) (ec99905_2041_1_1254 e))

private theorem ec99905_2041_1_1495 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_134 (ec99905_2041_1_576 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_197 (ec99905_2041_1_849 e) ec99905_2041_1_834 ec99905_2041_1_134 (ec99905_2041_1_576 e) ec99905_2041_1_327 ec99905_2041_1_375 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_906 e) ec99905_2041_1_88 ec99905_2041_1_178 (nat_lit 184467440737095516160) (ec99905_2041_1_903 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064684)) (ec99905_2041_1_1237 e))) (ec99905_2041_1_911 e ec99905_2041_1_54 (ec99905_2041_1_576 e) (ec99905_2041_1_557 e) (ec99905_2041_1_902 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_2041_1_1473 e ec_h0)

private theorem ec99905_2041_1_1498 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_134 (ec99905_2041_1_548 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_197 (ec99905_2041_1_835 e) ec99905_2041_1_834 ec99905_2041_1_134 (ec99905_2041_1_548 e) ec99905_2041_1_327 ec99905_2041_1_375 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_896 e) ec99905_2041_1_88 ec99905_2041_1_178 (nat_lit 184467440737095516160) (ec99905_2041_1_893 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064684)) (ec99905_2041_1_1234 e))) (ec99905_2041_1_899 e ec99905_2041_1_54 (ec99905_2041_1_548 e) (ec99905_2041_1_557 e) (ec99905_2041_1_894 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_2041_1_1480 e ec_h0)

private theorem ec99905_2041_1_1502 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1009 e) (Nat.add ec99905_2041_1_401 ec99905_2041_1_500) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_1009 e) ec99905_2041_1_160 (ec99905_2041_1_351 e) ec99905_2041_1_401 ec99905_2041_1_500 (ec99905_2041_1_1016 e ec99905_2041_1_88 ec99905_2041_1_315 (nat_lit 552) (ec99905_2041_1_1008 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2508)) (ec99905_2041_1_1296 e))) (ec99905_2041_1_1019 e (ec99905_2041_1_248 e) ec99905_2041_1_482 (nat_lit 25) (ec99905_2041_1_1002 e ec99905_2041_1_116 (ec99905_2041_1_248 e) (ec99905_2041_1_873 e) (ec99905_2041_1_1005 e))) (ec99905_2041_1_1474 e ec_h0)

private theorem ec99905_2041_1_1506 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1009 e) ec99905_2041_1_924 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1009 e) (Nat.add ec99905_2041_1_653 ec99905_2041_1_924) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1013 e ec99905_2041_1_653 ec99905_2041_1_924 Bool.true Bool.false (ec99905_2041_1_1502 e ec_h0)

private theorem ec99905_2041_1_1525 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) (Nat.add ec99905_2041_1_374 ec99905_2041_1_434) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1089 e ec99905_2041_1_134 (ec99905_2041_1_576 e) ec99905_2041_1_374 ec99905_2041_1_434 (ec99905_2041_1_1126 e (nat_lit 184467440737095516160) (ec99905_2041_1_1340 e)) (ec99905_2041_1_1084 e ec99905_2041_1_71 (ec99905_2041_1_576 e) (ec99905_2041_1_810 e) (ec99905_2041_1_1262 e)) (ec99905_2041_1_1495 e ec_h0)

private theorem ec99905_2041_1_1531 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) (Nat.mul (Nat.succ (nat_lit 24)) ec99905_2041_1_617) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1086 e ec99905_2041_1_617 Bool.true (nat_lit 24) (ec99905_2041_1_1525 e ec_h0)

private theorem ec99905_2041_1_1532 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) (Nat.add ec99905_2041_1_360 ec99905_2041_1_485) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1118 e ec99905_2041_1_134 (ec99905_2041_1_548 e) ec99905_2041_1_360 ec99905_2041_1_485 (ec99905_2041_1_1143 e (nat_lit 184467440737095516160) (ec99905_2041_1_1360 e)) (ec99905_2041_1_1112 e ec99905_2041_1_127 (ec99905_2041_1_548 e) (ec99905_2041_1_967 e) (ec99905_2041_1_1116 e)) (ec99905_2041_1_1498 e ec_h0)

private theorem ec99905_2041_1_1533 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) (Nat.mul (Nat.succ (nat_lit 24)) ec99905_2041_1_628) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1120 e ec99905_2041_1_628 Bool.true (nat_lit 24) (ec99905_2041_1_1532 e ec_h0)

private theorem ec99905_2041_1_1534 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) ec99905_2041_1_988 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) (Nat.add ec99905_2041_1_646 ec99905_2041_1_988) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1088 e ec99905_2041_1_646 ec99905_2041_1_988 Bool.true Bool.true (ec99905_2041_1_1531 e ec_h0)

private theorem ec99905_2041_1_1539 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) ec99905_2041_1_806 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) (Nat.add ec99905_2041_1_674 ec99905_2041_1_806) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1121 e ec99905_2041_1_674 ec99905_2041_1_806 Bool.true Bool.false (ec99905_2041_1_1533 e ec_h0)

private theorem ec99905_2041_1_1567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1009 e) (Nat.add ec99905_2041_1_653 ec99905_2041_1_924) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1506 e ec_h0 (ec99905_2041_1_1013 e ec99905_2041_1_519 ec99905_2041_1_808 Bool.false Bool.false (ec99905_2041_1_1017 e ec99905_2041_1_472 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_2041_1_1009 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_258 e) (nat_lit 0) ec99905_2041_1_428 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_2041_1_1009 e)) (ec99905_2041_1_1002 e ec99905_2041_1_72 (ec99905_2041_1_258 e) (ec99905_2041_1_746 e) (ec99905_2041_1_1221 e)) (ec99905_2041_1_261 (ec99905_2041_1_258 e) ec99905_2041_1_352 (ec99905_2041_1_158 (ec99905_2041_1_154 e) ((ec99905_2041_1_90 e).2 (ec99905_2041_1_918 e ec_h0)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))) (ec99905_2041_1_1017 e ec99905_2041_1_781 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_2041_1_1009 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_248 e) (ec99905_2041_1_258 e)) (ec99905_2041_1_569 e) ec99905_2041_1_658 ec99905_2041_1_372 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_2041_1_1009 e) (ec99905_2041_1_248 e) (ec99905_2041_1_258 e) ec99905_2041_1_484 ec99905_2041_1_432 (ec99905_2041_1_1008 e ec99905_2041_1_116 (ec99905_2041_1_248 e) (ec99905_2041_1_873 e) (ec99905_2041_1_1005 e)) (ec99905_2041_1_1008 e ec99905_2041_1_72 (ec99905_2041_1_258 e) (ec99905_2041_1_746 e) (ec99905_2041_1_1221 e))) (ec99905_2041_1_1002 e ec99905_2041_1_37 (ec99905_2041_1_569 e) ec99905_2041_1_313 (ec99905_2041_1_1274 e)) ((ec99905_2041_1_515 e).2.2.2.2.2.2.1 ((ec99905_2041_1_498 e).1 (ec99905_2041_1_1255 e ec_h0) (ec99905_2041_1_918 e ec_h0))))))

private theorem ec99905_2041_1_1590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) (Nat.add ec99905_2041_1_674 ec99905_2041_1_806) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1539 e ec_h0 (ec99905_2041_1_1120 e ec99905_2041_1_777 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_2041_1_1113 e) (ec99905_2041_1_784 e) (ec99905_2041_1_692 e) ec99905_2041_1_669 ec99905_2041_1_419 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_2041_1_1113 e) (ec99905_2041_1_534 e) (ec99905_2041_1_548 e) ec99905_2041_1_453 ec99905_2041_1_487 (ec99905_2041_1_1111 e ec99905_2041_1_69 (ec99905_2041_1_534 e) (ec99905_2041_1_811 e) (ec99905_2041_1_1270 e)) (ec99905_2041_1_1111 e ec99905_2041_1_127 (ec99905_2041_1_548 e) (ec99905_2041_1_967 e) (ec99905_2041_1_1116 e))) (ec99905_2041_1_1112 e ec99905_2041_1_28 (ec99905_2041_1_692 e) ec99905_2041_1_312 (ec99905_2041_1_1300 e)) (ec99905_2041_1_1361 e)))

private theorem ec99905_2041_1_1591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_160 (ec99905_2041_1_599 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 2508) ec99905_2041_1_220 (ec99905_2041_1_942 e) (Nat.add ec99905_2041_1_653 ec99905_2041_1_924) ec99905_2041_1_160 (ec99905_2041_1_599 e) (Nat.mul (nat_lit 552) ec99905_2041_1_277) (Nat.mul (nat_lit 25) ec99905_2041_1_421) (ec99905_2041_1_1019 e ec99905_2041_1_88 ec99905_2041_1_277 (nat_lit 552) (ec99905_2041_1_1002 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2508)) (ec99905_2041_1_1296 e))) (ec99905_2041_1_1016 e (ec99905_2041_1_569 e) ec99905_2041_1_421 (nat_lit 25) (ec99905_2041_1_1008 e ec99905_2041_1_37 (ec99905_2041_1_569 e) ec99905_2041_1_313 (ec99905_2041_1_1274 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_2041_1_1567 e ec_h0)

private theorem ec99905_2041_1_1603 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_962 e) (Nat.add ec99905_2041_1_288 ec99905_2041_1_371) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_965 e ec99905_2041_1_160 (ec99905_2041_1_599 e) ec99905_2041_1_288 ec99905_2041_1_371 (ec99905_2041_1_966 e ec99905_2041_1_88 ec99905_2041_1_199 (nat_lit 552) (ec99905_2041_1_954 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 151257188)) (ec99905_2041_1_1267 e))) (ec99905_2041_1_964 e (ec99905_2041_1_569 e) ec99905_2041_1_329 (nat_lit 25) (ec99905_2041_1_952 e ec99905_2041_1_8 (ec99905_2041_1_569 e) ec99905_2041_1_294 (ec99905_2041_1_1200 e))) (ec99905_2041_1_1591 e ec_h0)

private theorem ec99905_2041_1_1604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_962 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec99905_2041_1_578) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_970 e ec99905_2041_1_578 Bool.true (nat_lit 65535) (ec99905_2041_1_1603 e ec_h0)

private theorem ec99905_2041_1_1605 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_962 e) ec99905_2041_1_753 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_962 e) (Nat.add ec99905_2041_1_609 ec99905_2041_1_753) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_962 e) ec99905_2041_1_609 ec99905_2041_1_753 Bool.true Bool.true (ec99905_2041_1_1604 e ec_h0)

private theorem ec99905_2041_1_1623 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_962 e) (Nat.add ec99905_2041_1_609 ec99905_2041_1_753) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1605 e ec_h0 (ec99905_2041_1_970 e ec99905_2041_1_733 Bool.true (nat_lit 24) (ec99905_2041_1_965 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_2041_1_569 e)) (ec99905_2041_1_560 e ec99905_2041_1_161) ec99905_2041_1_385 ec99905_2041_1_585 (ec99905_2041_1_966 e (ec99905_2041_1_569 e) ec99905_2041_1_310 (nat_lit 65536) (ec99905_2041_1_954 e ec99905_2041_1_8 (ec99905_2041_1_569 e) ec99905_2041_1_294 (ec99905_2041_1_1200 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_2041_1_962 e) (ec99905_2041_1_534 e) ec99905_2041_1_161 ec99905_2041_1_412 ec99905_2041_1_299 (ec99905_2041_1_952 e ec99905_2041_1_61 (ec99905_2041_1_534 e) (ec99905_2041_1_750 e) (ec99905_2041_1_959 e)) (ec99905_2041_1_1041 e (nat_lit 1048576) (ec99905_2041_1_1281 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_2041_1_534 e)).2.1 ((ec99905_2041_1_515 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_545 e) (ec99905_2041_1_589 e) (ec99905_2041_1_423 e) (ec99905_2041_1_933 e)) (ec99905_2041_1_882 e ec_h0)) (ec99905_2041_1_90 e).1))))

private theorem ec99905_2041_1_1637 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_146 (ec99905_2041_1_577 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 151257188) ec99905_2041_1_125 (ec99905_2041_1_926 e) (Nat.add ec99905_2041_1_609 ec99905_2041_1_753) ec99905_2041_1_146 (ec99905_2041_1_577 e) (Nat.mul (nat_lit 9961472) ec99905_2041_1_235) (Nat.mul (nat_lit 25) ec99905_2041_1_400) (ec99905_2041_1_1041 e (nat_lit 9961472) (ec99905_2041_1_1281 e)) (ec99905_2041_1_966 e (ec99905_2041_1_534 e) ec99905_2041_1_400 (nat_lit 25) (ec99905_2041_1_954 e ec99905_2041_1_61 (ec99905_2041_1_534 e) (ec99905_2041_1_750 e) (ec99905_2041_1_959 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_2041_1_1623 e ec_h0)

private theorem ec99905_2041_1_1651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) (Nat.add ec99905_2041_1_365 ec99905_2041_1_462) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1118 e ec99905_2041_1_146 (ec99905_2041_1_577 e) ec99905_2041_1_365 ec99905_2041_1_462 (ec99905_2041_1_1143 e (nat_lit 9961472) (ec99905_2041_1_1360 e)) (ec99905_2041_1_1119 e (ec99905_2041_1_534 e) ec99905_2041_1_435 (nat_lit 25) (ec99905_2041_1_1112 e ec99905_2041_1_69 (ec99905_2041_1_534 e) (ec99905_2041_1_811 e) (ec99905_2041_1_1270 e))) (ec99905_2041_1_1637 e ec_h0)

private theorem ec99905_2041_1_1653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) ec99905_2041_1_991 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) (Nat.add ec99905_2041_1_622 ec99905_2041_1_991) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1121 e ec99905_2041_1_622 ec99905_2041_1_991 Bool.true Bool.true (ec99905_2041_1_1651 e ec_h0)

private theorem ec99905_2041_1_1740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1113 e) (Nat.add ec99905_2041_1_622 ec99905_2041_1_991) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1653 e ec_h0 (ec99905_2041_1_1590 e ec_h0)

private theorem ec99905_2041_1_1742 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_133 (ec99905_2041_1_717 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 18446744073709591462188) ec99905_2041_1_217 (ec99905_2041_1_1097 e) (Nat.add ec99905_2041_1_622 ec99905_2041_1_991) ec99905_2041_1_133 (ec99905_2041_1_717 e) (Nat.mul (nat_lit 4611686018427397865472) ec99905_2041_1_309) (Nat.mul (nat_lit 25) ec99905_2041_1_382) (ec99905_2041_1_1119 e ec99905_2041_1_88 ec99905_2041_1_309 (nat_lit 4611686018427397865472) (ec99905_2041_1_1112 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709591462188)) (ec99905_2041_1_1336 e))) (ec99905_2041_1_1117 e (ec99905_2041_1_692 e) ec99905_2041_1_382 (nat_lit 25) (ec99905_2041_1_1111 e ec99905_2041_1_28 (ec99905_2041_1_692 e) ec99905_2041_1_312 (ec99905_2041_1_1300 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_2041_1_1740 e ec_h0)

private theorem ec99905_2041_1_1745 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1069 e) (Nat.add ec99905_2041_1_333 ec99905_2041_1_452) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_1069 e) ec99905_2041_1_133 (ec99905_2041_1_717 e) ec99905_2041_1_333 ec99905_2041_1_452 (ec99905_2041_1_1075 e ec99905_2041_1_88 ec99905_2041_1_190 (nat_lit 4611686018427397865472) (ec99905_2041_1_1068 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709591462088)) (ec99905_2041_1_1284 e))) (ec99905_2041_1_1074 e (ec99905_2041_1_692 e) ec99905_2041_1_404 (nat_lit 25) (ec99905_2041_1_1072 e ec99905_2041_1_59 (ec99905_2041_1_692 e) (ec99905_2041_1_831 e) (ec99905_2041_1_1071 e))) (ec99905_2041_1_1742 e ec_h0)

private theorem ec99905_2041_1_1746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1069 e) ec99905_2041_1_606 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1069 e) (Nat.add ec99905_2041_1_594 ec99905_2041_1_606) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_1069 e) ec99905_2041_1_594 ec99905_2041_1_606 Bool.true Bool.false (ec99905_2041_1_1745 e ec_h0)

private theorem ec99905_2041_1_1747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1069 e) (Nat.add ec99905_2041_1_594 ec99905_2041_1_606) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1746 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_1069 e) ec99905_2041_1_581 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_2041_1_1069 e) (ec99905_2041_1_692 e) (ec99905_2041_1_705 e) ec99905_2041_1_392 ec99905_2041_1_291 (ec99905_2041_1_1068 e ec99905_2041_1_59 (ec99905_2041_1_692 e) (ec99905_2041_1_831 e) (ec99905_2041_1_1071 e)) (ec99905_2041_1_1072 e ec99905_2041_1_16 (ec99905_2041_1_705 e) ec99905_2041_1_293 (ec99905_2041_1_1256 e)) (ec99905_2041_1_591 e)))

private theorem ec99905_2041_1_1748 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_133 (ec99905_2041_1_740 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_192 (ec99905_2041_1_1038 e) (Nat.add ec99905_2041_1_594 ec99905_2041_1_606) ec99905_2041_1_133 (ec99905_2041_1_740 e) ec99905_2041_1_319 (Nat.mul (nat_lit 25) ec99905_2041_1_328) (ec99905_2041_1_1074 e ec99905_2041_1_88 ec99905_2041_1_215 (nat_lit 4611686018427397865472) (ec99905_2041_1_1072 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709591462088)) (ec99905_2041_1_1284 e))) (ec99905_2041_1_1075 e (ec99905_2041_1_705 e) ec99905_2041_1_328 (nat_lit 25) (ec99905_2041_1_1068 e ec99905_2041_1_16 (ec99905_2041_1_705 e) ec99905_2041_1_293 (ec99905_2041_1_1256 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_2041_1_1747 e ec_h0)

private theorem ec99905_2041_1_1750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_930 e) (Nat.add ec99905_2041_1_333 ec99905_2041_1_403) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_930 e) ec99905_2041_1_133 (ec99905_2041_1_740 e) ec99905_2041_1_333 ec99905_2041_1_403 (ec99905_2041_1_938 e ec99905_2041_1_88 ec99905_2041_1_190 (nat_lit 4611686018427397865472) (ec99905_2041_1_931 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709591462088)) (ec99905_2041_1_1264 e))) (ec99905_2041_1_937 e (ec99905_2041_1_705 e) ec99905_2041_1_291 (nat_lit 25) (ec99905_2041_1_928 e ec99905_2041_1_16 (ec99905_2041_1_705 e) ec99905_2041_1_293 (ec99905_2041_1_1191 e))) (ec99905_2041_1_1748 e ec_h0)

private theorem ec99905_2041_1_1751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_930 e) ec99905_2041_1_607 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_930 e) (Nat.add ec99905_2041_1_574 ec99905_2041_1_607) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_930 e) ec99905_2041_1_574 ec99905_2041_1_607 Bool.true Bool.false (ec99905_2041_1_1750 e ec_h0)

private theorem ec99905_2041_1_1752 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_930 e) (Nat.add ec99905_2041_1_574 ec99905_2041_1_607) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1751 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_930 e) ec99905_2041_1_587 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_2041_1_930 e) (ec99905_2041_1_705 e) (ec99905_2041_1_63 e) ec99905_2041_1_328 ec99905_2041_1_404 (ec99905_2041_1_931 e ec99905_2041_1_16 (ec99905_2041_1_705 e) ec99905_2041_1_293 (ec99905_2041_1_1191 e)) (ec99905_2041_1_928 e ec99905_2041_1_59 (ec99905_2041_1_63 e) (ec99905_2041_1_831 e) (ec99905_2041_1_929 e)) (ec99905_2041_1_1134 e ec_h0)))

private theorem ec99905_2041_1_1753 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_133 (ec99905_2041_1_109 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_192 (ec99905_2041_1_910 e) (Nat.add ec99905_2041_1_574 ec99905_2041_1_607) ec99905_2041_1_133 (ec99905_2041_1_109 e) ec99905_2041_1_319 (Nat.mul (nat_lit 25) ec99905_2041_1_392) (ec99905_2041_1_937 e ec99905_2041_1_88 ec99905_2041_1_215 (nat_lit 4611686018427397865472) (ec99905_2041_1_928 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18446744073709591462088)) (ec99905_2041_1_1264 e))) (ec99905_2041_1_938 e (ec99905_2041_1_63 e) ec99905_2041_1_392 (nat_lit 25) (ec99905_2041_1_931 e ec99905_2041_1_59 (ec99905_2041_1_63 e) (ec99905_2041_1_831 e) (ec99905_2041_1_929 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_2041_1_1752 e ec_h0)

private theorem ec99905_2041_1_1754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) (Nat.add ec99905_2041_1_361 ec99905_2041_1_512) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1089 e ec99905_2041_1_133 (ec99905_2041_1_109 e) ec99905_2041_1_361 ec99905_2041_1_512 (ec99905_2041_1_1126 e (nat_lit 4611686018427397865472) (ec99905_2041_1_1340 e)) (ec99905_2041_1_1087 e (ec99905_2041_1_63 e) ec99905_2041_1_468 (nat_lit 25) (ec99905_2041_1_1084 e ec99905_2041_1_126 (ec99905_2041_1_63 e) (ec99905_2041_1_980 e) (ec99905_2041_1_1078 e))) (ec99905_2041_1_1753 e ec_h0)

private theorem ec99905_2041_1_1755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) ec99905_2041_1_807 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) (Nat.add ec99905_2041_1_665 ec99905_2041_1_807) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1088 e ec99905_2041_1_665 ec99905_2041_1_807 Bool.true Bool.false (ec99905_2041_1_1754 e ec_h0)

private theorem ec99905_2041_1_1759 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) (Nat.add ec99905_2041_1_665 ec99905_2041_1_807) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1755 e ec_h0 (ec99905_2041_1_1086 e ec99905_2041_1_776 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_2041_1_1083 e) (ec99905_2041_1_623 e) (ec99905_2041_1_690 e) ec99905_2041_1_659 ec99905_2041_1_406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_2041_1_1083 e) (ec99905_2041_1_576 e) (ec99905_2041_1_63 e) ec99905_2041_1_450 ec99905_2041_1_475 (ec99905_2041_1_1080 e ec99905_2041_1_71 (ec99905_2041_1_576 e) (ec99905_2041_1_810 e) (ec99905_2041_1_1262 e)) (ec99905_2041_1_1080 e ec99905_2041_1_126 (ec99905_2041_1_63 e) (ec99905_2041_1_980 e) (ec99905_2041_1_1078 e))) (ec99905_2041_1_1084 e ec99905_2041_1_27 (ec99905_2041_1_690 e) ec99905_2041_1_297 (ec99905_2041_1_1292 e)) (ec99905_2041_1_1156 e ec_h0)))

private theorem ec99905_2041_1_1771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1083 e) (Nat.add ec99905_2041_1_646 ec99905_2041_1_988) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1534 e ec_h0 (ec99905_2041_1_1759 e ec_h0)

private theorem ec99905_2041_1_1774 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_145 (ec99905_2041_1_719 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 36893488147419143078188) ec99905_2041_1_183 (ec99905_2041_1_1046 e) (Nat.add ec99905_2041_1_646 ec99905_2041_1_988) ec99905_2041_1_145 (ec99905_2041_1_719 e) (Nat.mul (nat_lit 9223372036854785769472) ec99905_2041_1_296) (Nat.mul (nat_lit 25) ec99905_2041_1_381) (ec99905_2041_1_1087 e ec99905_2041_1_88 ec99905_2041_1_296 (nat_lit 9223372036854785769472) (ec99905_2041_1_1084 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36893488147419143078188)) (ec99905_2041_1_1327 e))) (ec99905_2041_1_1090 e (ec99905_2041_1_690 e) ec99905_2041_1_381 (nat_lit 25) (ec99905_2041_1_1080 e ec99905_2041_1_27 (ec99905_2041_1_690 e) ec99905_2041_1_297 (ec99905_2041_1_1292 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_2041_1_1771 e ec_h0)

private theorem ec99905_2041_1_1777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1181 e) (Nat.add ec99905_2041_1_332 ec99905_2041_1_451) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1188 e ec99905_2041_1_145 (ec99905_2041_1_719 e) ec99905_2041_1_332 ec99905_2041_1_451 (ec99905_2041_1_1186 e ec99905_2041_1_88 ec99905_2041_1_189 (nat_lit 9223372036854785769472) (ec99905_2041_1_1182 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36893488147419143078088)) (ec99905_2041_1_1378 e))) (ec99905_2041_1_1187 e (ec99905_2041_1_690 e) ec99905_2041_1_398 (nat_lit 25) (ec99905_2041_1_1185 e ec99905_2041_1_58 (ec99905_2041_1_690 e) (ec99905_2041_1_1150 e) (ec99905_2041_1_1183 e))) (ec99905_2041_1_1774 e ec_h0)

private theorem ec99905_2041_1_1778_s841_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1181 e) ec99905_2041_1_605 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1181 e) (Nat.add ec99905_2041_1_601 ec99905_2041_1_605) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_1181 e) ec99905_2041_1_601 ec99905_2041_1_605 Bool.true Bool.true (ec99905_2041_1_1777 e ec_h0)

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_2041_1_1778_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_2041_1_1778_s841_oai
